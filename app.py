"""PDF to EPUB converter - Streamlit app.

Keeps the table of contents, images, tables and bold titles.
Run with:  streamlit run app.py
"""

from __future__ import annotations

import ctypes
import datetime as dt
import functools
import html
import io
import logging
import re
import statistics
import threading
import uuid
import zipfile
from collections import Counter, defaultdict
from dataclasses import dataclass, field, replace

import pdfplumber
import pypdfium2 as pdfium
import pypdfium2.raw as pdfium_c
import streamlit as st
from pdfminer.pdftypes import resolve1
from PIL import Image

logging.getLogger("pdfminer").setLevel(logging.ERROR)

LIGATURES = {"\ufb00": "ff", "\ufb01": "fi", "\ufb02": "fl", "\ufb03": "ffi", "\ufb04": "ffl"}
# Adobe "Expert" fonts keep old-style numbers and small capitals in private codes,
# which a phone shows as blank boxes.
EXPERT = {**{0xF730 + i: str(i) for i in range(10)},
          **{0xF761 + i: chr(ord("A") + i) for i in range(26)}}
XML_BAD = re.compile("[^\x09\x0a\x0d\x20-\ud7ff\ue000-\ufffd\U00010000-\U0010ffff]")
CID = re.compile(r"\(cid:\d+\)")
END_PUNCT = re.compile(r"""[.!?…:"'”’」』\]\)>»*~\u3002\uff01\uff1f]\s*$""")
NEW_START = re.compile(r"""^\s*["'“‘「『\[\(<«A-Z0-9*•—–\-]""")
BULLET = re.compile(r"^\s*([•◦▪■●○‣➢]|[-–*]\s|\(?\d{1,2}[.)](\s|(?=[A-Z][a-z]))|\(?[a-z]\)\s)")
CHAPTER = re.compile(
    r"^\s*(chapter|prologue|epilogue|part|book|volume|vol\.|episode|ep\.|arc|interlude|"
    r"afterword|foreword|preface|introduction|appendix|bab)\b", re.I)
PAGE_NUM = re.compile(
    r"^\W*(page\s*|hal(aman)?\s*)?(\d{1,4}|[ivx]{1,7})(\s*(of|/|dari)\s*\d{1,4})?\W*$", re.I)
WEB_ADDRESS = re.compile(r"^\W*(https?://|www\.)\S+\W*$", re.I)
NOTE_MARK = re.compile(r"^\s*[*†‡§]")
LEADER = re.compile(r"((\.\s?){4,}|…{2,}|·{4,}|_{4,})\s*\d{0,4}\s*$")
CHAPTER_LINE = re.compile(
    r"^((chapter|ch\.?|episode|ep\.?|bab)\s*\d+\s*([:.\-–—]\s*[^.]{0,60})?|prologue|epilogue)$", re.I)
CONTENTS_WORDS = {"contents", "tableofcontents", "daftarisi", "toc"}
GENERIC_TITLE = re.compile(
    r"^\s*(cover|title ?page|copyright|contents|table of contents|toc|front matter)\s*$", re.I)
BOLD_NAME = re.compile(r"bold|black|heavy|demi|[-,]bd(it)?(mt)?$", re.I)
ITALIC_NAME = re.compile(r"italic|oblique|[-,](bd|light|medium|regular)?it(mt)?$", re.I)
SYMBOL_FONT = re.compile(r"wingding|webding|dingbat", re.I)
# Wingdings codes that mean something other than "bullet"
SYMBOLS = {"ü": "✓", "û": "✗", "þ": "☑", "ý": "☒", "¨": "☐", "è": "→", "à": "→", "ð": "→"}
WORD = re.compile(r"[^\W\d_]+(?:-[^\W\d_]+)*")
NUMBER = re.compile(r"\s*([<>≤≥~+\-–$%#]?\.?\d|N/?A\b|[-–—]\s*$)")  # a cell that starts like a value
UNITS = re.compile(r"\b(to|or|x|kg|lbs?|min|mins|sec|secs|reps?|sets?|na|n/a)\b", re.I)
SCREEN = 320  # width of the text on a phone, in CSS pixels
TABLE_FONTS = (("t3", 0.9), ("t5", 0.8), ("t9", 0.68))  # CSS class, size relative to the text
NO_SPACE_END = re.compile(r"\w-$|\S[\u2013\u2014]$")  # "self-" or a dash: join without a space


def clean(text: str) -> str:
    """Remove characters that would break the EPUB's XML."""
    text = XML_BAD.sub("", text)
    for bad, good in LIGATURES.items():
        text = text.replace(bad, good)
    text = text.translate(EXPERT)
    return text.replace("\uf0b7", "•").replace("\uf0a7", "•").replace("\xa0", " ")


def symbol(text: str) -> str:
    """The readable form of a character from a decorative symbol font."""
    code = ord(text[0])
    if 0xF000 <= code <= 0xF0FF:
        code -= 0xF000
    elif code > 0xFF:
        return text  # already a proper symbol
    return text if code <= 0x20 else SYMBOLS.get(chr(code), "•")


def vocabulary(pages) -> set:
    """Words that appear whole somewhere in the book (not first or last on a line)."""
    words = set()
    for page in pages:
        for line in page.lines:
            for word in WORD.findall(line.text.casefold())[1:-1]:
                words.add(word)
                words.update(word.split("-"))
    return words


def split_word(before: str, after: str, words) -> bool:
    """True when "before-" + "after" is one word that was broken only to fit the line."""
    head, tail = re.search(f"({WORD.pattern})-$", before.rstrip()), WORD.match(after)
    if not head or not tail or not after[0].islower():
        return False
    a, b = head[1].casefold(), tail[0].casefold()
    if "-" in a + b or f"{a}-{b}" in words:  # a compound such as self-aware
        return False
    if a + b in words:
        return True
    if a == b or (min(len(a), len(b)) > 2 and (a.endswith(b) or b.startswith(a))):
        return False  # doubled words such as tiba-tiba or anak-anaknya
    return not (a in words and b in words)


def norm(text: str) -> str:
    return re.sub(r"[\W_]+", "", text.casefold())


def esc(text: str) -> str:
    return html.escape(text, quote=True)


# ---------------------------------------------------------------- data model
@dataclass
class Line:
    x0: float
    top: float
    x1: float
    bottom: float
    runs: list  # [[text, (bold, italic, superscript)], ...] or [file, "img"]
    size: float
    first_w: float = 0.0  # width of the first word
    font: str = ""  # the font of most of its letters
    pitch: float = 0.0  # the usual distance between the lines around it (0 = not measured)

    @property
    def text(self) -> str:
        return "".join(t for t, s in self.runs if s != "img")

    @property
    def bold(self) -> bool:
        flags = [s[0] for t, s in self.runs if s != "img" and t.strip()]
        return bool(flags) and all(flags)


@dataclass
class Table:
    bbox: tuple
    bounds: list  # x positions of the column borders
    nrows: int
    cells: list  # {"r","c","rs","cs","box","lines","imgs"}
    header: bool = False

    @property
    def ncols(self) -> int:
        return len(self.bounds) - 1


@dataclass
class Pic:
    bbox: tuple
    src: tuple | None = None  # pixel size of the original image
    key: object = None  # PDF object id, used to spot repeats
    kind: str = "image"  # image | figure | split | dup
    stream: object = None  # the PDF image stream (for its transparency mask)


@dataclass
class PageData:
    width: float
    height: float
    lines: list
    tables: list
    pics: list
    links: list  # [(bbox, target page index)]
    garbled: bool = False
    angle: int = 0  # rotation needed when the page text is sideways
    curves: int = 0
    boxes: list = field(default_factory=list)  # bordered text boxes
    backing: list = field(default_factory=list)  # filled bars and badges, where a drawing has labels
    problem: str = ""  # why the page had to be kept as a picture


@dataclass
class Block:
    kind: str  # p | h | img | table | box
    page: int
    top: float
    lines: list = field(default_factory=list)
    obj: object = None
    level: int = 3
    align: str = ""
    title: str = ""
    anchors: list = field(default_factory=list)  # [(id, toc level)]
    bbox: tuple = ()

    @property
    def text(self) -> str:
        if not self.lines:
            return self.title
        out = self.lines[0].text
        for line in self.lines[1:]:
            out += ("" if NO_SPACE_END.search(out) else " ") + line.text
        return out


# ---------------------------------------------------------------- geometry
def area(b) -> float:
    return max(0, b[2] - b[0]) * max(0, b[3] - b[1])


def clip(b, width, height):
    return (max(0, b[0]), max(0, b[1]), min(width, b[2]), min(height, b[3]))


def inside(x, y, b, pad=0) -> bool:
    return b[0] - pad <= x <= b[2] + pad and b[1] - pad <= y <= b[3] + pad


def center(o):
    return (o.x0 + o.x1) / 2, (o.top + o.bottom) / 2


def cluster_rects(rects, gap):
    """Group rectangles that touch each other -> [(bbox, [indexes])]."""
    groups = []
    for i in sorted(range(len(rects)), key=lambda k: rects[k][1]):
        box, members = list(rects[i]), [i]
        merged = True
        while merged:
            merged = False
            for g in groups:
                o = g[0]
                if box[0] - gap <= o[2] and o[0] - gap <= box[2] and box[1] - gap <= o[3] and o[1] - gap <= box[3]:
                    box = [min(box[0], o[0]), min(box[1], o[1]), max(box[2], o[2]), max(box[3], o[3])]
                    members += g[1]
                    groups.remove(g)
                    merged = True
                    break
        groups.append((box, members))
    return [(tuple(b), m) for b, m in groups]


def cluster_values(values, tol=2.5):
    out = []
    for v in sorted(values):
        if not out or v - out[-1] > tol:
            out.append(v)
    return out


# ---------------------------------------------------------------- page extraction
def view_box(page):
    """Visible area of the page (CropBox inside MediaBox)."""
    m, c = page.mediabox, page.cropbox
    box = (max(m[0], c[0]), max(m[1], c[1]), min(m[2], c[2]), min(m[3], c[3]))
    return box if box[2] - box[0] > 1 and box[3] - box[1] > 1 else tuple(m)


def bezier_range(p0, p1, p2, p3):
    """Values a curve reaches along one axis: its ends and turning points."""
    a, b, c = p1 - p0, p2 - p1, p3 - p2
    qa, qb = a - 2 * b + c, 2 * (b - a)
    turns = []
    if abs(qa) < 1e-9:
        turns = [-a / qb] if abs(qb) > 1e-9 else []
    elif qb * qb >= 4 * qa * a:
        turns = [(-qb + s * (qb * qb - 4 * qa * a) ** 0.5) / (2 * qa) for s in (1, -1)]
    return [p0, p3] + [(1 - t) ** 3 * p0 + 3 * (1 - t) ** 2 * t * p1 + 3 * (1 - t) * t * t * p2 + t ** 3 * p3
                       for t in turns if 0 < t < 1]


def extent(o):
    """(x0, top, x1, bottom) of an object. pdfplumber looks only at where the segments of a
    curve end, so arcs and circles would come out too small and get cut off."""
    plain = o["x0"], o["top"], o["x1"], o["bottom"]
    if o.get("object_type") != "curve" or not o.get("path"):
        return plain
    xs, ys, now, start = [], [], None, None
    for op, *pts in o["path"]:
        if op == "h":
            now = start
        elif op in ("c", "v", "y") and now:
            first, second, end = pts if op == "c" else (now, *pts) if op == "v" else (pts[0], pts[1], pts[1])
            xs += bezier_range(now[0], first[0], second[0], end[0])
            ys += bezier_range(now[1], first[1], second[1], end[1])
            now = end
        elif pts:
            xs += [pt[0] for pt in pts]
            ys += [pt[1] for pt in pts]
            now = pts[-1]
            start = now if op == "m" else start
    return (min(xs), min(ys), max(xs), max(ys)) if xs else plain


def shift(o, box):
    x0, top, x1, bottom = extent(o)
    return (x0 - box[0], top - box[1], x1 - box[0], bottom - box[1])


def font_styles(page) -> dict:
    """fontname -> (bold, italic) read from the PDF font descriptors."""
    styles = {}
    try:
        fonts = resolve1((page.page_obj.resources or {}).get("Font")) or {}
        for ref in fonts.values():
            font = resolve1(ref)
            if "DescendantFonts" in font:
                font = resolve1(resolve1(font["DescendantFonts"])[0])
            desc = resolve1(font.get("FontDescriptor")) or {}
            raw = resolve1(desc.get("FontName") or font.get("BaseFont"))
            name = getattr(raw, "name", raw)
            if isinstance(name, bytes):
                name = name.decode("latin-1", "ignore")
            weight = resolve1(desc.get("FontWeight")) or 0
            flags = resolve1(desc.get("Flags")) or 0
            angle = resolve1(desc.get("ItalicAngle")) or 0
            styles[str(name)] = (weight >= 600 or bool(flags & (1 << 18)), abs(angle) > 3)
    except Exception:
        pass  # font names alone are used as a fallback
    return styles


def page_chars(page, box):
    """Visible horizontal characters -> (chars, garbled, rotation, boxes of sideways text)."""
    styles = font_styles(page)
    width, height = box[2] - box[0], box[3] - box[1]
    chars, angles, cids, sideways = [], Counter(), 0, []
    for c in page.chars:
        if CID.match(c["text"]):
            cids += 1
            continue
        a, b = c["matrix"][0], c["matrix"][1]
        if abs(b) > 0.2 * abs(a) or not c.get("upright", True):
            if abs(b) > 4 * abs(a):  # sideways text (not a diagonal watermark)
                angles[-90 if b > 0 else 90] += 1
                sideways.append(shift(c, box))
            continue
        x0, top, x1, bottom = shift(c, box)
        text = clean(c["text"])
        middle = (x0 + x1) / 2
        if not text or c["size"] < 3 or not inside(middle, (top + bottom) / 2, (0, 0, 2 * width, height)):
            continue
        name = str(c["fontname"])
        bold, italic = styles.get(name, (False, False))
        if SYMBOL_FONT.search(name):
            text = symbol(text)
        item = {"text": text, "x0": x0, "x1": x1, "top": top, "bottom": bottom, "size": c["size"],
                "font": name, "outside": middle > width,  # kept only if it belongs to a table
                "bold": bold or bool(BOLD_NAME.search(name)),
                "italic": italic or bool(ITALIC_NAME.search(name))}
        chars.append(item)
    chars = drop_twins(drop_hidden_text(chars))
    garbled = cids > 20 and cids > 0.3 * (len(chars) + cids)
    angle = 0
    if angles and sum(angles.values()) > max(40, len(chars)):
        angle = angles.most_common(1)[0][0]
    return chars, garbled, angle, sideways


def drop_hidden_text(chars):
    """Remove text that another text is printed over (shadows, text left under a table)."""
    runs = []  # characters in the order they were drawn, split where the pen jumps
    for i, ch in enumerate(chars):
        last = chars[runs[-1][-1]] if runs else None
        if (last and abs(ch["top"] - last["top"]) <= 0.3 * ch["size"]
                and -1 <= ch["x0"] - last["x0"] and ch["x0"] - last["x1"] <= 3 * ch["size"]):
            runs[-1].append(i)
        else:
            runs.append([i])

    def covers(a, b):
        overlap = min(a["x1"], b["x1"]) - max(a["x0"], b["x0"])
        return (overlap > 0.4 * min(a["x1"] - a["x0"], b["x1"] - b["x0"])
                and abs(a["top"] - b["top"]) < 0.5 * a["size"])

    text_of = lambda items: "".join(c["text"] for c in items).casefold()
    hidden, near = set(), defaultdict(list)
    for later in runs:
        ink = [chars[i] for i in later if not chars[i]["text"].isspace()]
        if not ink:
            continue
        x0, x1 = min(c["x0"] for c in ink), max(c["x1"] for c in ink)
        t0, t1 = min(c["top"] for c in ink), max(c["top"] for c in ink)
        reach = 0.5 * max(c["size"] for c in ink)
        band = int(ink[0]["top"] // 20)
        for earlier, ex0, ex1, under, et0, et1 in (r for k in (band - 1, band, band + 1) for r in near.get(k, ())):
            if ex1 <= x0 or ex0 >= x1 or et0 - t1 >= reach or t0 - et1 >= reach:
                continue  # not even on the same line
            hits = sum(any(covers(a, b) for b in ink) for a in under)
            if hits >= max(4, 0.3 * min(len(under), len(ink))):
                hidden.update(earlier)
                if text_of(under) == text_of(ink):  # the same words twice: fake bold
                    for c in ink:
                        c["bold"] = True
        near[band].append((later, x0, x1, ink, t0, t1))
    return [c for i, c in enumerate(chars) if i not in hidden]


def drop_twins(chars):
    """Keep one of two equal letters printed on the same spot: fake bold."""
    kept, seen = [], defaultdict(list)
    for c in chars:
        x0, top, width = c["x0"], c["top"], c["x1"] - c["x0"]
        gx, gy = int(x0 // 8), int(top // 8)
        twin = next((o for dx in (-1, 0, 1) for dy in (-1, 0, 1) for o in seen.get((c["text"], gx + dx, gy + dy), ())
                     if abs(o["x0"] - x0) < 0.45 * min(width, o["x1"] - o["x0"])
                     and abs(o["top"] - top) < 0.2 * c["size"]), None)
        if twin:
            twin["bold"] = True
            continue
        seen[(c["text"], gx, gy)].append(c)
        kept.append(c)
    return kept


def make_line(seg):
    """Turn characters (sorted left to right) into a Line with styled runs."""
    solid = [c for c in seg if not c["text"].isspace()]
    if not solid:
        return None
    size = Counter(round(c["size"] * 2) / 2 for c in solid).most_common(1)[0][0]
    base = statistics.median(c["bottom"] for c in solid)
    runs, prev, spaced, first_w = [], None, False, 0.0
    for c in seg:
        if c["text"].isspace():
            spaced = True
            continue
        if prev and (spaced or c["x0"] - prev["x1"] > 0.13 * size):
            first_w = first_w or prev["x1"] - solid[0]["x0"]
            runs[-1][0] += " "
        sup = c["size"] < 0.78 * size and c["bottom"] < base - 0.15 * size
        style = (c["bold"], c["italic"], sup)
        if runs and runs[-1][1] == style:
            runs[-1][0] += c["text"]
        else:
            runs.append([c["text"], style])
        prev, spaced = c, False
    x0, x1 = solid[0]["x0"], max(c["x1"] for c in solid)
    font = Counter(c.get("font", "") for c in solid).most_common(1)[0][0]
    # a raised first letter must not move the top of its line: the next line would seem far away
    top = min((c["top"] for c in solid if c["size"] <= 1.25 * size), default=min(c["top"] for c in solid))
    return Line(x0, top, x1, max(c["bottom"] for c in solid),
                runs, size, first_w or x1 - x0, font)


def build_lines(chars):
    """Group characters into text segments (split at wide gaps / column gutters)."""
    rows = []  # [top, bottom, chars]
    for c in sorted(chars, key=lambda c: (c["top"], c["x0"])):
        mid = (c["top"] + c["bottom"]) / 2
        for row in reversed(rows[-6:]):
            if row[0] <= mid <= row[1] or c["top"] <= (row[0] + row[1]) / 2 <= c["bottom"]:
                row[2].append(c)
                if c["bottom"] - c["top"] > row[1] - row[0]:
                    row[0], row[1] = c["top"], c["bottom"]
                break
        else:
            rows.append([c["top"], c["bottom"], [c]])
    lines = []
    for _, _, row in rows:
        row.sort(key=lambda c: c["x0"])
        seg, last = [], None
        for c in row:
            if not c["text"].isspace():
                if last and c["x0"] - last["x1"] > max(1.4 * max(c["size"], last["size"]), 11):
                    lines.append(make_line(seg))
                    seg = []
                last = c
            seg.append(c)
        lines.append(make_line(seg))
    return [l for l in lines if l]


def is_colored(obj) -> bool:
    color = obj.get("non_stroking_color")
    if not obj.get("fill") or not isinstance(color, (tuple, list)):
        return False
    if len(color) == 4:  # CMYK
        return any(isinstance(v, (int, float)) and v > 0.02 for v in color)
    return any(isinstance(v, (int, float)) and v < 0.98 for v in color)


def is_white(color) -> bool:
    """A plain gray, RGB or CMYK colour that looks like paper."""
    values = color if isinstance(color, (tuple, list)) else (color,)
    if not all(isinstance(v, (int, float)) for v in values):
        return False
    if len(values) == 4:  # CMYK
        return all(v <= 0.02 for v in values)
    return len(values) in (1, 3) and all(v >= 0.98 for v in values)


def visible_shapes(page):
    """The page without its invisible rectangles. Desktop publishing programs (QuarkXPress,
    InDesign) put a white, borderless frame behind each text block, which would otherwise
    be read as the borders of a table or of a text box."""
    colored = [o for o in [*page.rects, *page.curves]
               if o.get("fill") and not is_white(o.get("non_stroking_color"))]

    def seen(o):
        if o.get("object_type") != "rect" or o.get("stroke"):
            return True
        if o.get("fill") and not is_white(o.get("non_stroking_color")):
            return True
        # white on top of a colour (a cell of a shaded panel) can be seen
        return any(o["x0"] < c["x1"] and c["x0"] < o["x1"] and o["top"] < c["bottom"] and c["top"] < o["bottom"]
                   for c in colored)

    return page.filter(seen)


def extract_tables(page, box, chars):
    """Find tables drawn with borders -> (tables, characters outside them, single cells)."""
    count = len(page.lines) + len(page.rects) + len(page.curves)
    if not count or count > 5000:
        return [], chars, []
    try:
        finder = page.debug_tablefinder()
        found = finder.tables
    except Exception:
        return [], chars, []
    width, height = box[2] - box[0], box[3] - box[1]
    tables, used = [], set()
    for t in sorted(found, key=lambda t: -area(t.bbox)):
        move = lambda b: (b[0] - box[0], b[1] - box[1], b[2] - box[0], b[3] - box[1])
        bbox = move(t.bbox)
        boxes = [move(c) for c in t.cells if c]
        xs = cluster_values([b[0] for b in boxes] + [b[2] for b in boxes])
        ys = cluster_values([b[1] for b in boxes] + [b[3] for b in boxes])
        if len(xs) < 2 or len(ys) < 2 or bbox[2] - bbox[0] < 30:
            continue
        if area(bbox) > 0.6 * width * height and (len(xs) == 2 or len(ys) == 2):
            continue  # a frame around the page, not a table
        near = lambda vals, v: min(range(len(vals)), key=lambda i: abs(vals[i] - v))
        cells = []
        for b in boxes:
            c0, c1, r0, r1 = near(xs, b[0]), near(xs, b[2]), near(ys, b[1]), near(ys, b[3])
            cells.append({"r": r0, "c": c0, "rs": max(1, r1 - r0), "cs": max(1, c1 - c0),
                          "box": b, "chars": [], "imgs": []})
        mine = []
        for i, ch in enumerate(chars):
            if i in used:
                continue
            x, y = (ch["x0"] + ch["x1"]) / 2, (ch["top"] + ch["bottom"]) / 2
            if inside(x, y, bbox, 1):
                for cell in cells:
                    if inside(x, y, cell["box"]):
                        cell["chars"].append(ch)
                        mine.append(i)
                        break
        filled = sum(any(not c["text"].isspace() for c in cell["chars"]) for cell in cells)
        if not filled or (len(cells) >= 4 and filled < 0.35 * len(cells)):
            continue  # empty grid: most likely a chart or drawing
        used.update(mine)
        first = [c for cell in cells if cell["r"] == 0 for c in cell["chars"] if not c["text"].isspace()]
        shaded = any(is_colored(r) and inside(r["x0"] - box[0] + r["width"] / 2,
                                              r["top"] - box[1] + r["height"] / 2,
                                              (bbox[0], ys[0], bbox[2], ys[1]))
                     for r in page.rects)
        header = len(ys) > 2 and bool(first) and (all(c["bold"] for c in first) or shaded)
        for cell in cells:
            cell["lines"] = build_lines(cell.pop("chars"))
        tables.append(Table(bbox, xs, len(ys) - 1, cells, header))
    single = [(c[0] - box[0], c[1] - box[1], c[2] - box[0], c[3] - box[1]) for c in finder.cells
              if not any(inside((c[0] + c[2]) / 2, (c[1] + c[3]) / 2, t.bbox) for t in found)]
    return tables, [c for i, c in enumerate(chars) if i not in used], single


def page_pics(page, box):
    pics = []
    for im in page.images:
        bbox = shift(im, box)
        if min(bbox[2] - bbox[0], bbox[3] - bbox[1]) < 4 or area(bbox) < 60:
            continue
        pics.append(Pic(bbox, tuple(im.get("srcsize") or ()) or None,
                        getattr(im.get("stream"), "objid", None), stream=im.get("stream")))
    return pics


def is_round(o) -> bool:
    """A circle or an ellipse: curved segments only. It is a part of a drawing, not a frame for text."""
    ops = [step[0] for step in o.get("path") or ()]
    return o.get("object_type") == "curve" and ops.count("c") >= 3 and not any(op in ("l", "v", "y") for op in ops)


def find_boxes(page, box, lines, tables, single_cells):
    """Bordered or shaded boxes around text (notes, status windows)."""
    width, height = box[2] - box[0], box[3] - box[1]
    shapes = [shift(o, box) for o in [*page.rects, *page.curves, *page.lines]]
    if len(shapes) > 6000:
        return []
    boxes = []
    framed = [shift(o, box) for o in [*page.rects, *page.curves]
              if (o.get("stroke") or is_colored(o)) and not is_round(o)]
    for b in framed + single_cells:  # single cells: boxes drawn as four separate lines
        w, h = b[2] - b[0], b[3] - b[1]
        if w < 100 or h < 18 or area(b) > 0.6 * width * height:
            continue
        if any(inside((b[0] + b[2]) / 2, (b[1] + b[3]) / 2, t.bbox, 3) for t in tables):
            continue
        within = [ln for ln in lines if inside(*center(ln), b)]
        if not within or max(ln.x1 - ln.x0 for ln in within) < 0.25 * w:
            continue
        # a chart also has a frame, but with many shapes inside it
        others = sum(1 for s in shapes if inside((s[0] + s[2]) / 2, (s[1] + s[3]) / 2, b, -2)
                     and s[2] - s[0] < 0.9 * w and s[3] - s[1] < 0.9 * h)
        if others > 3 or any(inside(b[0], b[1], k, 3) and inside(b[2], b[3], k, 3) for k in boxes):
            continue
        boxes.append(clip(b, width, height))
    return boxes


def arrow_head(b, obj) -> bool:
    """A small filled triangle: the tip of a connector in a flow chart."""
    w, h = b[2] - b[0], b[3] - b[1]
    return (obj["object_type"] == "curve" and bool(obj.get("fill")) and 2 <= min(w, h) and max(w, h) <= 16
            and len({(round(x), round(y)) for x, y in obj.get("pts") or ()}) in (3, 4))


def drawn_shapes(page, box):
    """-> [(box, object)] of everything drawn, except frames around the whole page."""
    width, height = box[2] - box[0], box[3] - box[1]
    objs = [*page.rects, *page.curves, *page.lines]
    if len(objs) > 6000:
        return []
    shapes = [(shift(o, box), o) for o in objs]
    return [(b, o) for b, o in shapes if not (b[2] - b[0] > 0.95 * width and b[3] - b[1] > 0.9 * height)]


def backings(page, box):
    """Filled bars and badges that the label of a drawing may sit on."""
    width, height = box[2] - box[0], box[3] - box[1]
    return [b for b, o in drawn_shapes(page, box)
            if o.get("fill") and o.get("object_type") != "line" and b[2] - b[0] >= 8 and b[3] - b[1] >= 8
            and area(b) <= 0.45 * width * height]


def art_page(page, box, pics, width, height):
    """A page that is only drawing (no text at all) is one picture, not a few pieces of it."""
    parts = [p.bbox for p in pics]
    objs = [*page.rects, *page.curves, *page.lines]
    if len(objs) <= 6000:
        parts += [shift(o, box) for o in objs]
    b = union(parts)
    b = clip((b[0] - 2, b[1] - 2, b[2] + 2, b[3] + 2), width, height)
    return (0, 0, width, height) if area(b) > 0.85 * width * height else b


def outside_of(obj, areas, box) -> bool:
    x, y = (obj["x0"] + obj["x1"]) / 2 - box[0], (obj["top"] + obj["bottom"]) / 2 - box[1]
    return not any(inside(x, y, a, 1) for a in areas)


def find_diagrams(page, box, chars):
    """Flow charts (boxes of text joined by arrows) are kept whole, as one picture."""
    width, height = box[2] - box[0], box[3] - box[1]
    shapes = drawn_shapes(page, box)
    if not any(arrow_head(b, o) for b, o in shapes):
        return []
    ink = [((c["x0"] + c["x1"]) / 2, (c["top"] + c["bottom"]) / 2) for c in chars if not c["text"].isspace()]
    found = []
    for bbox, members in cluster_rects([b for b, _ in shapes], 8):
        group = [shapes[i] for i in members]
        if not any(arrow_head(b, o) for b, o in group):
            continue
        frames = [b for b, o in group if o["object_type"] != "line" and b[2] - b[0] >= 40 and b[3] - b[1] >= 14
                  and sum(inside(x, y, b) for x, y in ink) >= 3]
        if len(cluster_rects(frames, 2)) < 2:  # shapes that touch are one box (or a table)
            continue
        parts = [bbox] + [(x, y, x, y) for x, y in ink if inside(x, y, bbox, 4)]
        found.append(clip((min(p[0] for p in parts) - 3, min(p[1] for p in parts) - 3,
                           max(p[2] for p in parts) + 3, max(p[3] for p in parts) + 3), width, height))
    return found


def close_to(a, b, gap) -> bool:
    """Two areas that stand in line with each other, no further than `gap` apart."""
    dx = max(b[0] - a[2], a[0] - b[2], 0)
    dy = max(b[1] - a[3], a[1] - b[3], 0)
    return min(dx, dy) == 0 and max(dx, dy) <= gap


def union(boxes):
    return (min(b[0] for b in boxes), min(b[1] for b in boxes),
            max(b[2] for b in boxes), max(b[3] for b in boxes))


def find_figures(page, box, lines, tables, boxes=()):
    """Vector drawings (charts, diagrams) are kept as pictures.
    -> (pictures, lines outside them, text boxes that are not part of a picture)."""
    width, height = box[2] - box[0], box[3] - box[1]
    boxes = list(boxes)
    taken = [t.bbox for t in tables] + boxes
    shapes, curvy, axis = [], [], []
    for b, o in drawn_shapes(page, box):
        w, h = b[2] - b[0], b[3] - b[1]
        if any(inside((b[0] + b[2]) / 2, (b[1] + b[3]) / 2, k, 3) for k in taken):
            continue
        shapes.append(b)
        curvy.append(o["object_type"] != "rect" and w > 3 and h > 3)
        axis.append((w <= 3 and h >= 40) or (h <= 3 and w >= 60))
    if not shapes:
        return [], lines, boxes

    groups = cluster_rects(shapes, 8)
    seeds = []
    for k, (bbox, members) in enumerate(groups):
        w, h = bbox[2] - bbox[0], bbox[3] - bbox[1]
        bends = sum(curvy[i] for i in members)
        chart = len(members) >= 8 or bends >= 2 or (bends and any(axis[i] for i in members))
        if w >= 60 and h >= 40 and chart:
            seeds.append(k)

    def words_in(area_box):
        return [ln for ln in lines if inside(*center(ln), area_box)]

    def small_print(found):
        return len(found) <= 3 and all(len(ln.text) <= 30 for ln in found)

    figures, used = [], set()
    for k in sorted(seeds, key=lambda k: -area(groups[k][0])):
        if k in used:
            continue
        used.add(k)
        current, growing = groups[k][0], True
        while growing:  # take in the loose parts of the same drawing: tips, keys, bases
            growing = False
            for j, (other, _) in enumerate(groups):
                rule = ((other[3] - other[1] <= 3 and other[2] - other[0] >= 0.6 * width)
                        or (other[2] - other[0] <= 3 and other[3] - other[1] >= 0.6 * height))
                if j not in used and not rule and close_to(current, other, 24) and (
                        area(other) <= 0.5 * area(current) and small_print(words_in(other)) or j in seeds):
                    current, growing = union([current, other]), True
                    used.add(j)
            for frame in list(boxes):  # the lowest step of a pyramid, a key in a frame
                inner = words_in(frame)
                if close_to(current, frame, 24) and sum(len(ln.text) for ln in inner) <= 40 and (
                        min(current[2], frame[2]) - max(current[0], frame[0]) > 0.5 * (frame[2] - frame[0])):
                    current, growing = union([current, frame]), True
                    boxes.remove(frame)
        bbox = clip(current, width, height)
        w, h = bbox[2] - bbox[0], bbox[3] - bbox[1]
        within = words_in(bbox)
        if sum(len(l.text) for l in within) > 400 or sum(
                (l.x1 - l.x0) * (l.bottom - l.top) for l in within) > 0.25 * w * h:
            continue  # decoration around normal text
        grown = (bbox[0] - 24, bbox[1] - 14, bbox[2] + 24, bbox[3] + 14)
        labels = [l for l in lines if inside(*center(l), grown) and len(l.text) <= 30]
        whole = union([bbox] + [(l.x0, l.top, l.x1, l.bottom) for l in labels + within])
        whole = (whole[0] - 2, whole[1] - 2, whole[2] + 2, whole[3] + 2)
        figures.append(Pic(clip(whole, width, height), kind="figure"))
        lines = [l for l in lines if l not in labels and l not in within]
    return figures, lines, boxes


def compose(a, b):
    """The matrix that applies `a` first and then `b` (PDF order: a, b, c, d, e, f)."""
    return (a[0] * b[0] + a[1] * b[2], a[0] * b[1] + a[1] * b[3],
            a[2] * b[0] + a[3] * b[2], a[2] * b[1] + a[3] * b[3],
            a[4] * b[0] + a[5] * b[2] + b[4], a[4] * b[1] + a[5] * b[3] + b[5])


def drawn_parts(pdf_page, limit=4000):
    """Paths, gradient fills and placed drawings as pdfium sees them, in points from the top-left
    of the page. pdfplumber cannot see gradient fills, so the levels of a pyramid made of them
    would otherwise be cut off."""
    kinds = [pdfium_c.FPDF_PAGEOBJ_PATH, pdfium_c.FPDF_PAGEOBJ_SHADING, pdfium_c.FPDF_PAGEOBJ_FORM]
    space, found = {0: (1, 0, 0, 1, 0, 0)}, []
    try:
        for n, obj in enumerate(pdf_page.get_objects(filter=kinds, max_depth=4)):
            if n > limit:
                return []
            matrix = space.get(obj.level)
            if matrix is None:
                continue
            if obj.type == pdfium_c.FPDF_PAGEOBJ_FORM:  # what is inside is measured in the form's own units
                space[obj.level + 1] = compose(obj.get_matrix().get(), matrix)
                continue
            left, bottom, right, top = obj.get_bounds()
            corners = [(left, bottom), (left, top), (right, bottom), (right, top)]
            found += [[matrix[0] * x + matrix[2] * y + matrix[4] for x, y in corners]
                      + [matrix[1] * x + matrix[3] * y + matrix[5] for x, y in corners]]
        parts = []
        for xs, ys in ((f[:4], f[4:]) for f in found):
            ax, ay = to_view(pdf_page, min(xs), max(ys))
            bx, by = to_view(pdf_page, max(xs), min(ys))
            parts.append((min(ax, bx), min(ay, by), max(ax, bx), max(ay, by)))
        return parts
    except Exception:
        return []


def ink_in(pdf_page):
    """-> function(box): how much of the box is painted (0..1), from a small picture of the page."""
    image = pdf_page.render(scale=0.5).to_pil().convert("L")
    levels = image.histogram()
    paper = max(range(256), key=levels.__getitem__)
    ink = image.point([0 if abs(v - paper) <= 12 else 255 for v in range(256)])

    def painted(b):
        x0, y0, x1, y1 = (round(v / 2) for v in b)
        x0, y0 = max(0, x0), max(0, y0)
        x1, y1 = min(ink.width, max(x1, x0 + 1)), min(ink.height, max(y1, y0 + 1))
        if x1 <= x0 or y1 <= y0:
            return 0.0
        crop = ink.crop((x0, y0, x1, y1)).histogram()
        return crop[255] / max(1, (x1 - x0) * (y1 - y0))
    return painted


def complete_figures(pdf_page, figures, lines, width, height):
    """Take the parts that pdfplumber cannot see (gradient fills) into the drawing they touch,
    so that no level of a pyramid or end of a chart is cut off."""
    if not figures:
        return
    parts = drawn_parts(pdf_page)
    if not parts:
        return
    painted = None

    def inner(b):
        return [ln for ln in lines if inside(*center(ln), b)]

    for pic in figures:
        first = current = tuple(pic.bbox)
        growing = True
        while growing:
            growing = False
            for part in parts:
                w, h = part[2] - part[0], part[3] - part[1]
                if (w < 2 and h < 2) or (part[0] >= current[0] - 1 and part[1] >= current[1] - 1
                                         and part[2] <= current[2] + 1 and part[3] <= current[3] + 1):
                    continue
                rule = (h <= 3 and w >= 0.6 * width) or (w <= 3 and h >= 0.6 * height)
                page_wide = (w > 0.9 * width and h > 0.9 * height) or w * h > 0.5 * width * height
                if rule or page_wide or not close_to(current, part, 10):
                    continue
                if len([ln for ln in inner(part) if not inside(*center(ln), current)]) >= 3:
                    continue  # a panel behind running text
                try:
                    painted = painted or ink_in(pdf_page)
                    if painted(part) < 0.15:  # clipped away or white: nothing to see
                        continue
                except Exception:
                    return
                current, growing = union([current, part]), True
        if current != first:
            current = (current[0] - 2, current[1] - 2, current[2] + 2, current[3] + 2)
        current = clip(current, width, height)
        if (area(current) > 3.5 * area(first) or area(current) > 0.6 * width * height
                or sum(len(ln.text) for ln in inner(current)) > 250):
            continue  # too much: it was not part of the drawing
        pic.bbox = current


def to_view(page, x, y):
    """PDF coordinates -> points from the top-left of the visible page."""
    width, height = page.get_size()
    dx, dy = ctypes.c_int(), ctypes.c_int()
    pdfium_c.FPDF_PageToDevice(page, 0, 0, int(width * 10), int(height * 10), 0, x, y, dx, dy)
    return dx.value / 10, dy.value / 10


def page_links(doc, page):
    """Clickable links that jump to another page of the same PDF."""
    links = []
    pos, link = ctypes.c_int(0), pdfium_c.FPDF_LINK()
    while pdfium_c.FPDFLink_Enumerate(page, pos, link):
        rect = pdfium_c.FS_RECTF()
        if not pdfium_c.FPDFLink_GetAnnotRect(link, rect):
            continue
        dest = pdfium_c.FPDFLink_GetDest(doc, link)
        if not dest:
            action = pdfium_c.FPDFLink_GetAction(link)
            if action and pdfium_c.FPDFAction_GetType(action) == pdfium_c.PDFACTION_GOTO:
                dest = pdfium_c.FPDFAction_GetDest(doc, action)
        if not dest:
            continue
        target = pdfium_c.FPDFDest_GetDestPageIndex(doc, dest)
        if target >= 0:
            ax, ay = to_view(page, rect.left, rect.top)
            bx, by = to_view(page, rect.right, rect.bottom)
            links.append(((min(ax, bx), min(ay, by), max(ax, bx), max(ay, by)), target))
    return links


def bookmarks(doc):
    """PDF outline -> [(level, title, page index, y or None)]."""
    out = []
    try:
        for mark in doc.get_toc():
            title = " ".join(clean(mark.get_title()).split())
            dest = mark.get_dest()
            index = dest.get_index() if dest else None
            if not title or index is None or index < 0 or index >= len(doc):
                continue
            mode, pos = dest.get_view()
            raw = 0
            if mode == pdfium_c.PDFDEST_VIEW_XYZ and len(pos) >= 2:
                raw = pos[1]
            elif mode in (pdfium_c.PDFDEST_VIEW_FITH, pdfium_c.PDFDEST_VIEW_FITBH) and pos:
                raw = pos[0]
            y = to_view(doc[index], 0, raw)[1] if raw else None
            out.append((mark.level + 1, title, index, y))
    except Exception:
        pass  # broken outline: other TOC sources are used
    return out


def extract_pages(data, password, doc, progress):
    pages = []
    with pdfplumber.open(io.BytesIO(data), password=password) as pdf:
        total = len(pdf.pages)
        for i, page in enumerate(pdf.pages):
            progress(0.7 * i / total, f"Reading page {i + 1} of {total}")
            try:
                box = view_box(page)
                shown = visible_shapes(page)
                chars, garbled, angle, sideways = page_chars(page, box)
                rest, diagrams = shown, find_diagrams(shown, box, chars)
                if diagrams:  # nothing inside a flow chart is read as text or as a table
                    rest = shown.filter(functools.partial(outside_of, areas=diagrams, box=box))
                    chars = [c for c in chars if not any(inside(
                        (c["x0"] + c["x1"]) / 2, (c["top"] + c["bottom"]) / 2, d) for d in diagrams)]
                tables, chars, single = extract_tables(rest, box, chars)
                chars = [c for c in chars if not c["outside"]]
                lines = build_lines(chars)
                boxes = find_boxes(rest, box, lines, tables, single)
                figures, lines, boxes = find_figures(rest, box, lines, tables, boxes)
                figures += [Pic(d, kind="figure") for d in diagrams]
                for pic in figures:  # keep axis titles that run up the side of a chart
                    extra = [s for s in sideways if close_to(pic.bbox, s, 30)]
                    pic.bbox = union([pic.bbox, *extra])
                pdf_page = doc[i]
                complete_figures(pdf_page, figures, lines, box[2] - box[0], box[3] - box[1])
                pics = page_pics(rest, box) + figures
                if figures and not lines and not tables:
                    pics = [Pic(art_page(shown, box, pics, box[2] - box[0], box[3] - box[1]), kind="figure")]
                pages.append(PageData(box[2] - box[0], box[3] - box[1], lines, tables,
                                      pics, page_links(doc, pdf_page),
                                      garbled, angle, len(page.curves), boxes,
                                      backings(shown, box) if figures else []))
            except Exception as error:
                # Keep the page as a picture instead of failing the whole book.
                w, h = doc[i].get_size()
                pages.append(PageData(w, h, [], [], [], [], garbled=True,
                                      problem=f"{type(error).__name__}: {error}"))
            page.close()
    return pages


# ---------------------------------------------------------------- whole-book analysis
LEADER_NUM = re.compile(r"((\.\s?){4,}|…{2,}|·{4,})\s*\d{1,4}\s*$")


def body_size(pages) -> float:
    sizes = Counter()
    for page in pages:
        for line in page.lines:
            sizes[round(line.size * 2) / 2] += len(line.text)
    return sizes.most_common(1)[0][0] if sizes else 11.0


def remove_headers_footers(pages, body):
    def key(line, page):
        if line.bottom <= page.height * 0.10:
            zone = "top"
        # an advert line with a web address often sits a little higher than the page number
        elif line.top >= page.height * (0.8 if WEB_ADDRESS.match(line.text.strip()) else 0.89):
            zone = "bottom"
        else:
            return None
        return zone, re.sub(r"\d+", "#", " ".join(line.text.split()).casefold())

    seen = defaultdict(set)
    for i, page in enumerate(pages):
        for line in page.lines:
            k = key(line, page)
            if k:
                seen[k].add(i)
    for page in pages:
        keep = []
        for line in page.lines:
            k = key(line, page)
            if k:
                if PAGE_NUM.match(line.text.strip()) and line.size <= body * 1.2:
                    continue
                small = line.size < body * 0.95 or WEB_ADDRESS.match(line.text.strip())
                needed = 3 if small else max(3, 0.2 * len(pages))
                if line.size <= body * 1.15 and len(seen[k]) >= needed:
                    continue
            keep.append(line)
        page.lines = keep


def remove_decorations(pages):
    """Drop logos and watermarks that repeat on many pages."""
    counts = Counter()
    for page in pages:
        counts.update({p.key for p in page.pics if p.key is not None})
    limit = max(4, 0.3 * len(pages))
    for page in pages:
        keep = []
        for pic in page.pics:
            if pic.key is not None and counts[pic.key] >= limit:
                b = clip(pic.bbox, page.width, page.height)
                in_margin = b[3] <= page.height * 0.12 or b[1] >= page.height * 0.88
                behind_text = sum(inside(*center(l), b) for l in page.lines) >= 3
                background = area(b) >= 0.8 * page.width * page.height
                if in_margin or behind_text or background:
                    continue
            keep.append(pic)
        page.pics = keep


CAPTION = re.compile(r"^(fig(ure)?|table|chart|graph|source|image|photo|exhibit|note)s?\b", re.I)


def attach_labels(pages, body):
    """Put the keys and axis titles of a chart into its picture. They are short, and set
    in another font or a smaller size than the running text."""
    fonts = Counter()
    for page in pages:
        for line in page.lines:
            fonts[line.font] += len(line.text)
    usual = fonts.most_common(1)[0][0] if fonts else ""
    for page in pages:
        for pic in page.pics:
            if pic.kind != "figure":
                continue
            for _ in range(3):
                found = []
                for ln in page.lines:
                    text = ln.text.strip()
                    if len(text) > 40 or text.endswith((".", "!", "?", ":")) or CAPTION.match(text):
                        continue
                    if ln.size <= 0.9 * body:  # small print: a chart title, a key, an axis label
                        reach = 4 * body
                    elif ln.size <= 1.05 * body and ln.font != usual and not ln.bold:
                        reach = 2.2 * body
                    else:
                        continue  # a heading or running text
                    mine = (ln.x0, ln.top, ln.x1, ln.bottom)
                    mine = union([mine] + [b for b in page.backing  # a bar or badge behind it belongs to it
                                           if inside(*center(ln), b) and area(b) <= 40 * max(area(mine), 100)])
                    if not close_to(pic.bbox, mine, reach):
                        continue
                    between = union([pic.bbox, mine])
                    if any(other is not ln and other.size > 0.9 * body and inside(*center(other), between)
                           for other in page.lines):
                        continue  # running text stands between it and the picture
                    found.append(ln)
                if not found:
                    break
                pic.bbox = clip(union([pic.bbox] + [(ln.x0 - 2, ln.top - 2, ln.x1 + 2, ln.bottom + 2)
                                                    for ln in found]
                                      + [b for ln in found for b in page.backing if inside(*center(ln), b)
                                         and area(b) <= 40 * max((ln.x1 - ln.x0) * (ln.bottom - ln.top), 100)]),
                                page.width, page.height)
                page.lines = [ln for ln in page.lines if ln not in found]


def mark_split_images(pages):
    """A picture broken over two pages is shown once, complete."""
    for first, second in zip(pages, pages[1:]):
        for a in first.pics:
            for b in second.pics:
                if a.key is None or a.key != b.key or a.kind != "image" or b.kind != "image":
                    continue
                aw, ah = a.bbox[2] - a.bbox[0], a.bbox[3] - a.bbox[1]
                if (abs(aw - (b.bbox[2] - b.bbox[0])) < 2 and abs(ah - (b.bbox[3] - b.bbox[1])) < 2
                        and abs(a.bbox[0] - b.bbox[0]) < 2 and ah > 0.15 * first.height
                        and a.bbox[3] > 0.85 * first.height and b.bbox[1] < 0.15 * second.height):
                    a.kind, b.kind = "split", "dup"


def content_edges(pages, body):
    """Left and right text margins, separately for odd and even pages."""
    edges = {}
    for parity in (0, 1):
        lines = [l for i, p in enumerate(pages) if i % 2 == parity
                 for l in p.lines if abs(l.size - body) <= 1]
        if lines:
            lefts = sorted(l.x0 for l in lines)
            rights = sorted(l.x1 for l in lines)
            edges[parity] = (lefts[int(len(lefts) * 0.03)], rights[int((len(rights) - 1) * 0.97)])
    return edges


def page_edges(edges, index, page):
    left, right = edges.get(index % 2) or edges.get(1 - index % 2) or (page.width * 0.1, page.width * 0.9)
    if right > page.width or right - left < page.width * 0.3:
        left, right = page.width * 0.1, page.width * 0.9
    return left, right


def line_pitch(pages, body):
    """-> function(size): the usual distance between two lines of text set in that size.
    Text, listings and notes of one book are often spaced differently."""
    by_size = defaultdict(list)
    for page in pages:
        lines = sorted(page.lines, key=lambda l: l.top)
        for a, b in zip(lines, lines[1:]):
            if abs(a.size - b.size) <= 0.3 and 0.8 * a.size < b.top - a.top < 3 * a.size:
                by_size[round(a.size * 2) / 2].append(b.top - a.top)

    def usual(gaps):
        gaps = sorted(gaps)
        return gaps[int(len(gaps) * 0.3)]
    main = by_size.get(round(body * 2) / 2)
    ratio = usual(main) / body if main and len(main) >= 8 else 1.35

    def pitch(size):
        gaps = by_size.get(round(size * 2) / 2)
        return usual(gaps) if gaps and len(gaps) >= 8 else size * ratio
    return pitch


def set_line_pitch(pages, body):
    """Give every line the usual distance between the lines around it, as measured on its own page:
    one book can mix text, listings and notes that are spaced differently."""
    fallback = line_pitch(pages, body)
    for page in pages:
        lines = sorted(page.lines, key=lambda l: l.top)
        gaps = [(b.top - a.top, a.size) if abs(a.size - b.size) <= 0.3 and 0.8 * a.size < b.top - a.top < 2.2 * a.size
                else None for a, b in zip(lines, lines[1:])]
        for i, line in enumerate(lines):
            near = sorted(g for g, size in filter(None, gaps[max(0, i - 6):i + 6]) if abs(size - line.size) <= 0.3)
            line.pitch = near[len(near) // 2] if len(near) >= 3 else fallback(line.size)


def merge_rows(lines, sep=" "):
    """Join the segments that sit on the same visual line."""
    rows = []
    for line in sorted(lines, key=lambda l: (l.top + l.bottom, l.x0)):
        prev = rows[-1] if rows else None
        if prev and min(line.bottom, prev.bottom) - max(line.top, prev.top) > 0.5 * min(
                line.bottom - line.top, prev.bottom - prev.top):
            a, b = (prev, line) if prev.x0 <= line.x0 else (line, prev)
            dropcap = len(a.text.strip()) == 1 and a.size >= 1.5 * b.size
            runs = [list(r) for r in a.runs]
            if not dropcap:
                runs.append([sep, (False, False, False)])
            runs += [list(r) for r in b.runs]
            size = a.size if len(a.text) >= len(b.text) else b.size
            rows[-1] = Line(a.x0, min(a.top, b.top), max(a.x1, b.x1), max(a.bottom, b.bottom),
                            runs, size, a.first_w, a.font if len(a.text) >= len(b.text) else b.font)
        else:
            rows.append(line)
    return rows


def row_link(row, links):
    y = (row.top + row.bottom) / 2
    for box, target in links:
        if box[1] - 1 <= y <= box[3] + 1 and box[0] < row.x1 and box[2] > row.x0:
            return target
    return None


def contents_pages(pages) -> set:
    """Indexes of the printed 'Contents' pages."""
    found = set()
    for i, page in enumerate(pages[:max(30, len(pages) // 5)]):
        rows = merge_rows(page.lines, "\t")
        if not rows:
            continue
        leaders = sum(bool(LEADER_NUM.search(r.text)) for r in rows)
        linked = sum(row_link(r, page.links) is not None for r in rows)
        titled = any(norm(r.text) in CONTENTS_WORDS for r in rows[:5])
        numbered = sum(bool(re.search(r"\d{1,4}\s*$", r.text)) for r in rows)
        mostly_links = linked >= 3 and linked >= 0.6 * len(rows)
        if (leaders >= 4
                or (titled and (linked >= 3 or leaders >= 2 or numbered >= 3))
                or (mostly_links and linked >= 5)
                or (i - 1 in found and (leaders >= 3 or mostly_links))):
            found.add(i)
    return found


def toc_from_contents(pages, found):
    """[(level, title, page or None, None)] read from the printed contents pages."""
    entries, open_entry = [], False
    for i in sorted(found):
        page = pages[i]
        for row in merge_rows(page.lines, "\t"):
            numbered = bool(LEADER_NUM.search(row.text) or re.search(r"\t\s*\d{1,4}\s*$", row.text))
            title = LEADER.sub("", row.text)
            title = re.sub(r"(\t|\.{2,})\s*\d{1,4}\s*$", "", title)
            title = " ".join(title.split()).strip(" .·…_")
            if not title or norm(title) in CONTENTS_WORDS or PAGE_NUM.match(title):
                continue
            target = row_link(row, page.links)
            if target in found or (target is None and not numbered):
                open_entry = False
                continue
            if open_entry and entries and target is not None and entries[-1][2] == target:
                entries[-1][1] += " " + title  # a long title wrapped onto two lines
            else:
                entries.append([row.x0, title, target])
            open_entry = not numbered
    if not entries:
        return []
    indents = cluster_values([e[0] for e in entries], 8)

    def level(x):
        if len(indents) > 4:  # centred titles: indentation means nothing
            return 1
        return min(3, 1 + min(range(len(indents)), key=lambda k: abs(indents[k] - x)))

    return [(level(x), title, target, None) for x, title, target in entries]


# ---------------------------------------------------------------- page layout
def borderless_tables(lines, body, width):
    """Rows of column-aligned short texts form a table drawn without borders."""
    rows = []  # [top, bottom, lines]
    for line in sorted(lines, key=lambda l: (l.top, l.x0)):
        if rows and (line.top + line.bottom) / 2 < rows[-1][1]:
            rows[-1][2].append(line)
            rows[-1][1] = max(rows[-1][1], line.bottom)
        else:
            rows.append([line.top, line.bottom, [line]])
    tables, used, i = [], set(), 0
    while i < len(rows):
        j = i
        while j < len(rows) and len(rows[j][2]) >= 2 and (j == i or rows[j][0] - rows[j - 1][1] < 2.2 * body):
            j += 1
        if j - i >= 3:
            cells = [l for r in rows[i:j] for l in r[2]]
            cols = []
            for l in sorted(cells, key=lambda l: l.x0):
                if cols and l.x0 <= cols[-1][1] + 3:
                    cols[-1][1] = max(cols[-1][1], l.x1)
                else:
                    cols.append([l.x0, l.x1])
            widths = sorted(l.x1 - l.x0 for l in cells)
            fill = statistics.median(sum(l.x1 - l.x0 for l in r[2]) for r in rows[i:j]) / width
            if len(cols) >= 3:
                looks_right = widths[len(widths) // 2] < 0.3 * width and fill < 0.8
            else:
                looks_right = len(cols) == 2 and widths[-1] < 0.32 * width
            if looks_right and not any(LEADER.search(l.text) for l in cells):
                bounds = [cols[0][0]] + [c[0] - 4 for c in cols[1:]] + [cols[-1][1]]
                grid = []
                for r, (top, bottom, row) in enumerate(rows[i:j]):
                    for c, (x0, x1) in enumerate(cols):
                        grid.append({"r": r, "c": c, "rs": 1, "cs": 1,
                                     "box": (bounds[c], top, bounds[c + 1], bottom),
                                     "lines": [l for l in row if x0 - 1 <= l.x0 <= x1], "imgs": []})
                header = all(l.bold for l in rows[i][2])
                box = (cols[0][0], rows[i][0], cols[-1][1], rows[j - 1][1])
                tables.append(Table(box, bounds, j - i, grid, header))
                used.update(id(l) for l in cells)
        i = max(j, i + 1)
    return tables, [l for l in lines if id(l) not in used]


def is_two_column(lines, left, right):
    mid = (left + right) / 2
    wide = 0.25 * (right - left)
    a = [l for l in lines if l.x1 <= mid + 4]
    b = [l for l in lines if l.x0 >= mid - 4]
    if sum(l.x1 - l.x0 > wide for l in a) < 5 or sum(l.x1 - l.x0 > wide for l in b) < 5:
        return False
    if len(lines) - len(a) - len(b) > 0.5 * (len(a) + len(b)):
        return False
    shared = (min(max(l.bottom for l in a), max(l.bottom for l in b))
              - max(min(l.top for l in a), min(l.top for l in b)))
    return shared > 0.4 * (max(l.bottom for l in lines) - min(l.top for l in lines))


def order_elements(lines, objects, left, right):
    """-> [(element, column left, column right)] in reading order."""
    def box(o):
        return (o.x0, o.top, o.x1, o.bottom) if isinstance(o, Line) else o.bbox

    if not is_two_column(lines, left, right):
        items = merge_rows(lines) + objects
        return [(o, left, right) for o in sorted(items, key=lambda o: (box(o)[1], box(o)[0]))]
    mid = (left + right) / 2
    out, band = [], []

    def flush():
        for first_column in (True, False):
            side = [o for o in band if (box(o)[0] + box(o)[2] <= 2 * mid) == first_column]
            if not side:
                continue
            a, b = min(box(o)[0] for o in side), max(box(o)[2] for o in side)
            items = merge_rows([o for o in side if isinstance(o, Line)])
            items += [o for o in side if not isinstance(o, Line)]
            out.extend((o, a, b) for o in sorted(items, key=lambda o: box(o)[1]))
        band.clear()

    for o in sorted(lines + objects, key=lambda o: box(o)[1]):
        b = box(o)
        if b[0] < mid - 6 and b[2] > mid + 6:  # full width: ends both columns
            flush()
            out.append((o, left, right))
        else:
            band.append(o)
    flush()
    return out


def is_centered(line, left, right) -> bool:
    w = right - left
    if min(line.x0 - left, right - line.x1) <= 0.06 * w:
        return False
    offset = abs(line.x0 + line.x1 - left - right) / 2
    return offset < 0.012 * w or (offset < 0.035 * w and line.x1 - line.x0 < 0.7 * w)


def alignment(line, left, right) -> str:
    if is_centered(line, left, right):
        return "center"
    if line.x0 - left > 0.4 * (right - left) and right - line.x1 < 0.03 * (right - left):
        return "right"
    return ""


def heading_level(line, body, left, right, spaced) -> int:
    """0 = normal text, 1-3 = heading level."""
    text = line.text.strip()
    if len(text) > 160 or not re.search(r"\w", text):
        return 0
    ratio = line.size / body
    if ratio >= 1.15:
        return 1 if ratio >= 1.6 else 2 if ratio >= 1.3 else 3
    centred = is_centered(line, left, right)
    if spaced and CHAPTER_LINE.match(text):
        return 2
    if CHAPTER.match(text) and len(text) <= 80 and (line.bold or centred):
        return 2
    if (line.bold and len(text) <= 90 and text[-1] not in ".,;:" and not text[0].islower()
            and not BULLET.match(text) and line.x1 - line.x0 < 0.85 * (right - left)
            and (spaced or centred)):
        return 3
    return 0


class Flow:
    """Turns lines in reading order into paragraphs and headings."""

    def __init__(self, body, pitch, headings=True):
        self.body, self.pitch, self.headings = body, pitch, headings
        self.blocks, self.waiting = [], []
        self.cur, self.last, self.dropcap = None, None, ""
        self.words = frozenset()  # vocabulary of the book

    def close(self):
        if self.cur:
            self.blocks.append(self.cur)
        self.blocks += self.waiting
        self.cur, self.waiting = None, []

    def unfinished(self) -> bool:
        if not self.cur or self.cur.kind != "p":
            return False
        line, _, _, right = self.last
        return right - line.x1 < 2.5 * self.body and not END_PUNCT.search(line.text)

    def add_object(self, block):
        if self.unfinished():
            self.waiting.append(block)  # do not cut a sentence in two
        else:
            self.close()
            self.blocks.append(block)

    def add_line(self, line, page, left, right):
        text = line.text.strip()
        if len(text) == 1 and text.isalpha() and line.size >= 1.8 * self.body:
            self.dropcap = text  # large first letter: glue it to the next line
            return
        if self.dropcap and line.runs and line.runs[0][1] != "img":
            line.runs[0][0] = self.dropcap + line.runs[0][0]
            self.dropcap = ""
        spaced = (not self.last or self.last[1] != page
                  or line.top - self.last[0].top > 1.3 * (self.last[0].pitch or self.pitch(self.last[0].size)))
        level = heading_level(line, self.body, left, right, spaced) if self.headings else 0
        kind = "h" if level else "p"
        if not self.cur or self.cur.kind != kind or self.breaks(line, page, left, right, level):
            self.close()
            self.cur = Block(kind, page, line.top, [line], level=level or 3,
                             align=alignment(line, left, right))
        else:
            self.cur.lines.append(line)
            if self.cur.align != alignment(line, left, right):
                self.cur.align = ""
        self.last = (line, page, left, right)

    def breaks(self, line, page, left, right, level) -> bool:
        """Does this line start a new paragraph?"""
        prev, prev_page, prev_left, prev_right = self.last
        body = self.body
        if abs(prev.size - line.size) > max(0.8, 0.08 * body):
            return True
        if level:  # join the wrapped lines of one title
            return level != self.cur.level or page != prev_page or line.top - prev.bottom > 0.9 * line.size
        if page == prev_page and line.top - prev.top > 1.3 * (line.pitch or self.pitch(line.size)) + 1:
            return True
        if re.search(r"\w-$", prev.text.rstrip()) and line.text[:1].islower():
            return False  # the sentence plainly goes on
        if BULLET.match(line.text):
            return True
        room, ends = prev_right - prev.x1, END_PUNCT.search(prev.text)
        item = self.cur.lines[0]
        if BULLET.match(item.text) and item.x0 + 0.4 * body < line.x0 < item.x0 + 4 * body:
            return bool(ends) and room > line.first_w + 2 * body  # the hanging part of a list item
        if (not ends and room < 0.5 * body and item.x0 + 0.8 * body < line.x0 < item.x0 + 4 * body
                and not is_centered(line, left, right)):
            return False  # a hanging indent (chat comments, profile entries) under a full line
        centred = is_centered(line, left, right) and is_centered(prev, prev_left, prev_right)
        if (not ends and line.text[:1].islower() and not prev.text.rstrip().endswith(":")
                and (centred or room < 0.3 * (prev_right - prev_left))):
            return False  # the sentence plainly goes on
        if abs(line.x0 - prev.x0) > 2 and (  # equal left edges = an indented block, not centred text
                is_centered(line, left, right) or is_centered(prev, prev_left, prev_right)):
            return True
        indent, prev_indent = line.x0 - left, prev.x0 - prev_left
        if indent - prev_indent > 0.8 * body and not BULLET.match(prev.text):
            return True
        # A line that ended although the next word still fitted is a real line break.
        return room > line.first_w + 0.5 * body and bool(ends or NEW_START.match(line.text))


class Renderer:
    """Turns parts of PDF pages into the image files of the EPUB."""

    def __init__(self, doc, max_px):
        self.doc, self.max_px, self.files = doc, max_px, {}

    def save(self, img, min_width=0) -> str:
        if img.mode in ("RGBA", "LA", "PA") or "transparency" in img.info:
            img = img.convert("RGBA")
            background = Image.new("RGB", img.size, "white")
            background.paste(img, mask=img.getchannel("A"))
            img = background
        elif img.mode not in ("RGB", "L"):
            img = img.convert("RGB")
        if 0 < img.width < min_width:  # enlarge tiny originals to their printed size
            factor = min(min_width / img.width, self.max_px / img.height, 3)
            if factor > 1:
                img = img.resize((round(img.width * factor), round(img.height * factor)), Image.LANCZOS)
        if max(img.size) > self.max_px:
            img.thumbnail((self.max_px, self.max_px), Image.LANCZOS)
        buffer = io.BytesIO()
        if img.getcolors(1024):
            img.save(buffer, "PNG", optimize=True)
            ext = "png"
        else:
            img.save(buffer, "JPEG", quality=88)
            ext = "jpg"
        name = f"img{len(self.files) + 1:04d}.{ext}"
        self.files[name] = buffer.getvalue()
        return name

    def render(self, index, bbox, dpi, rotate=0):
        page = self.doc[index]
        width, height = page.get_size()
        x0, y0, x1, y1 = clip(bbox, width, height)
        scale = min(dpi / 72, self.max_px / max(x1 - x0, y1 - y0, 1))
        image = page.render(scale=scale, crop=(x0, height - y1, width - x1, y0)).to_pil()
        page.close()
        return image.rotate(rotate, expand=True) if rotate else image

    def original(self, index, pic):
        """The complete embedded picture, for when the page cuts part of it off."""
        page = self.doc[index]

        def distance(obj):
            left, _, _, top = obj.get_bounds()
            x, y = to_view(page, left, top)
            return abs(x - pic.bbox[0]) + abs(y - pic.bbox[1])

        try:
            same_size = [o for o in page.get_objects(filter=[pdfium_c.FPDF_PAGEOBJ_IMAGE])
                         if tuple(o.get_px_size()) == pic.src]
            if same_size:
                obj = min(same_size, key=distance)
                image = obj.get_bitmap(render=False).to_pil()  # raw pixels: never clipped
                a, _, _, d, _, _ = obj.get_matrix().get()
                image = add_transparency(image, pic.stream)
                if d < 0:
                    image = image.transpose(Image.FLIP_TOP_BOTTOM)
                if a < 0:
                    image = image.transpose(Image.FLIP_LEFT_RIGHT)
                return image
        except Exception:
            pass  # fall back to rendering the visible part
        return None


def add_transparency(image, stream):
    """Apply the soft mask of a PDF image, if it has a simple 8-bit one."""
    mask = resolve1(stream.attrs.get("SMask")) if stream is not None else None
    if mask is None:
        return image
    width, height = resolve1(mask.attrs.get("Width")), resolve1(mask.attrs.get("Height"))
    data = mask.get_data()
    if resolve1(mask.attrs.get("BitsPerComponent")) != 8 or len(data) < width * height:
        return image
    alpha = Image.frombytes("L", (width, height), data[: width * height]).resize(image.size)
    image = image.convert("RGBA")
    image.putalpha(alpha)
    return image


def merge_tiles(pics):
    """Join pictures that touch or overlap (sliced or layered images)."""
    plain = [p for p in pics if p.kind in ("image", "figure")]
    merged = []
    for box, members in cluster_rects([p.bbox for p in plain], 1.5):
        merged.append(plain[members[0]] if len(members) == 1 else Pic(box, kind="figure"))
    return merged + [p for p in pics if p.kind == "split"]


def picture_block(renderer, index, page, pic, left, right):
    visible = clip(pic.bbox, page.width, page.height)
    if visible[2] - visible[0] < 4 or visible[3] - visible[1] < 4 or area(visible) < 40:
        return None
    image, box = None, visible
    if pic.src and pic.kind != "figure" and (pic.kind == "split" or area(visible) < 0.995 * area(pic.bbox)):
        image = renderer.original(index, pic)  # never deliver a cut picture
        if image:
            box = pic.bbox
    if image is None:
        dpi = 200
        if pic.src:
            dpi = min(300, max(150, pic.src[0] / max(pic.bbox[2] - pic.bbox[0], 1) * 72))
        image = renderer.render(index, visible, dpi)
    width = right - left
    percent = round(100 * (box[2] - box[0]) / width)
    percent = 100 if percent >= 85 else max(4, percent)
    align = "center"
    if percent < 80:
        if box[0] - left < 0.05 * width and right - box[2] > 0.25 * width:
            align = "left"
        elif right - box[2] < 0.05 * width and box[0] - left > 0.25 * width:
            align = "right"
    name = renderer.save(image, min_width=9 * percent)
    tall = box[3] - box[1] > 0.7 * page.height
    return Block("img", index, visible[1], bbox=visible,
                 obj={"name": name, "percent": percent, "align": align, "full": tall and not page.lines})


def split_footnotes(lines, body, floor):
    """-> (other lines, small-print lines at the foot of the page, below `floor`)."""
    above = sorted(lines, key=lambda ln: ln.top)
    notes = []
    while above and above[-1].size <= 0.93 * body and above[-1].top > floor:
        notes.insert(0, above.pop())
    if not notes or not any(ln.size > 0.93 * body for ln in above):
        return lines, []
    # Print only slightly smaller than the text must look like a whole footnote: it starts
    # with a mark and ends here. A note that runs on to the next page stays in the text flow.
    if any(ln.size > 0.88 * body for ln in notes) and not (
            NOTE_MARK.match(notes[0].text) and END_PUNCT.search(notes[-1].text)):
        return lines, []
    ids = {id(ln) for ln in notes}
    return [ln for ln in lines if id(ln) not in ids], notes


def level_tables(blocks, body):
    """Give tables that stand side by side the same height, so they are read left to right."""
    band = []
    for block in sorted(blocks, key=lambda b: b.bbox[1]):
        x0, top, x1, bottom = block.bbox
        if band and top - band[0].bbox[1] <= 2.5 * body and all(
                x1 <= b.bbox[0] + 2 or x0 >= b.bbox[2] - 2 for b in band):
            block.bbox = (x0, band[0].bbox[1], x1, bottom)
            band.append(block)
        else:
            band = [block]


def page_blocks(flow, renderer, index, page, left, right, body, table_mode):
    """Add everything on one page to the flow, in reading order."""
    width, height = page.width, page.height
    lines = list(page.lines)
    text_length = sum(len(l.text) for l in lines)
    covers = lambda p: area(clip(p.bbox, width, height)) >= 0.8 * width * height
    background = any(covers(p) for p in page.pics)
    outlined = not (lines or page.tables or page.pics) and page.curves > 20
    if page.garbled or page.angle or outlined or (background and text_length < 200 and not page.tables):
        page_picture(flow, renderer, index, page)
        return
    pics = [p for p in page.pics if p.kind != "dup" and not (background and covers(p))]

    kept = []
    for pic in merge_tiles(pics):
        over = [l for l in lines if inside(*center(l), pic.bbox)]
        if over:
            if sum(len(l.text) for l in over) > 300:
                continue  # a background panel behind normal text
            pic.kind = "figure"  # labels printed on the picture stay on it
            ids = {id(l) for l in over}
            lines = [l for l in lines if id(l) not in ids]
        kept.append(pic)

    extra, lines = borderless_tables(lines, body, right - left)
    tables = page.tables + extra
    loose = []
    for pic in kept:
        visible = clip(pic.bbox, width, height)
        cx, cy = (visible[0] + visible[2]) / 2, (visible[1] + visible[3]) / 2
        small = visible[3] - visible[1] <= 1.8 * body and visible[2] - visible[0] <= 4 * body
        cell = next((c for t in tables if inside(cx, cy, t.bbox)
                     for c in t.cells if inside(cx, cy, c["box"])), None)
        line = next((l for l in lines if l.top - 2 <= cy <= l.bottom + 2), None) if small else None
        if area(visible) < 40:
            continue
        if cell:
            cell["imgs"].append(renderer.save(renderer.render(index, visible, 200)))
        elif line:  # a tiny icon inside a sentence
            run = [renderer.save(renderer.render(index, visible, 200)), "img"]
            line.runs.insert(0 if visible[0] < line.x0 else len(line.runs), run)
        else:
            loose.append(pic)

    if table_mode != "image":
        tables = [part for table in tables for part in unfold(table, flow.words)]
    objects = []
    for table in tables:
        if table_mode == "image" and table.bbox[2] <= width + 1:
            name = renderer.save(renderer.render(index, table.bbox, 220))
            objects.append(Block("img", index, table.bbox[1], bbox=table.bbox,
                                 obj={"name": name, "percent": 100, "align": "center", "full": False}))
        else:
            table.end = (index, table.bbox[3])
            objects.append(Block("table", index, table.bbox[1], bbox=table.bbox, obj=table))
    level_tables(objects, body)
    objects += [b for b in (picture_block(renderer, index, page, p, left, right) for p in loose) if b]
    for frame in page.boxes:
        inner = [ln for ln in lines if inside(*center(ln), frame)]
        if not inner:
            continue
        ids = {id(ln) for ln in inner}
        lines = [ln for ln in lines if id(ln) not in ids]
        sub = Flow(flow.body, flow.pitch, headings=False)
        padding = max(0, min(ln.x0 for ln in inner) - frame[0])
        for ln in merge_rows(inner):
            sub.add_line(ln, index, frame[0] + padding, frame[2] - padding)
        sub.close()
        block = Block("box", index, frame[1], bbox=frame, obj=sub.blocks)
        above = min(ln.top for ln in inner) - frame[1]
        below = frame[3] - max(ln.bottom for ln in inner)
        # an edge cut by a page break has other padding than the edge opposite to it
        block.cut_top, block.cut_bottom = above - below > 8, abs(below - above) > 8
        block.last_page, block.last_bottom = index, frame[3]
        block.room = frame[2] - padding - max(sub.last[0].x1, 0)  # space left on its last line
        objects.append(block)
    floor = max([0.6 * height] + [b.bbox[3] - 2 for b in objects])  # notes come after any picture
    lines, notes = split_footnotes(lines, body, floor)
    for element, col_left, col_right in order_elements(lines, objects, left, right):
        if isinstance(element, Line):
            flow.add_line(element, index, col_left, col_right)
        else:
            flow.add_object(element)
    if notes:  # placed after the sentence that continues on the next page
        sub = Flow(flow.body, flow.pitch, headings=False)
        for ln in merge_rows(notes):
            sub.add_line(ln, index, left, right)
        sub.close()
        for block in sub.blocks:
            flow.add_object(block)


def page_picture(flow, renderer, index, page):
    """Show the whole page as one picture (scans, sideways pages, unreadable pages)."""
    flow.close()
    width, height = page.width, page.height
    name = renderer.save(renderer.render(index, (0, 0, width, height), 220, page.angle))
    flow.blocks.append(Block("img", index, 0, bbox=(0, 0, width, height),
                             obj={"name": name, "percent": 100, "align": "center", "full": True}))


def safe_page_blocks(flow, renderer, index, page, *layout):
    """page_blocks(), falling back to a picture of the page if it fails."""
    saved = (list(flow.blocks), flow.cur and replace(flow.cur, lines=list(flow.cur.lines)),
             list(flow.waiting), flow.last, flow.dropcap)
    try:
        page_blocks(flow, renderer, index, page, *layout)
    except Exception as error:
        flow.blocks, flow.cur, flow.waiting, flow.last, flow.dropcap = saved
        page.problem, page.angle = f"{type(error).__name__}: {error}", 0
        page_picture(flow, renderer, index, page)


# ---------------------------------------------------------------- tables to HTML
def is_cjk(ch: str) -> bool:
    return bool(ch) and ("\u3040" <= ch <= "\u30ff" or "\u3400" <= ch <= "\u9fff" or "\uff00" <= ch <= "\uffef")


def lines_html(lines, glued=(), words=frozenset()) -> str:
    """Join wrapped lines back into flowing text, keeping bold and italic."""
    runs, prev = [], None
    for line in lines:
        if runs and runs[-1][1] != "img" and id(line) not in glued:
            text = runs[-1][0]
            if text.endswith("\u00ad"):
                runs[-1][0] = text[:-1]
            elif NO_SPACE_END.search(text):
                if split_word(prev.text, line.text, words):
                    runs[-1][0] = text[:-1]
            elif not (is_cjk(text[-1:]) and is_cjk(line.text[:1])):
                runs[-1][0] = text + " "
        elif runs and id(line) not in glued:
            runs.append([" ", (False, False, False)])
        prev = line
        for text, style in line.runs:
            if runs and style != "img" and runs[-1][1] == style:
                runs[-1][0] += text
            else:
                runs.append([text, style])
    out = []
    for text, style in runs:
        if style == "img":
            out.append(f'<img class="inline" src="../images/{text}" alt=""/>')
            continue
        piece = esc(text)
        bold, italic, sup = style
        if sup:
            piece = f"<sup>{piece}</sup>"
        if italic:
            piece = f"<i>{piece}</i>"
        if bold:
            piece = f"<b>{piece}</b>"
        out.append(piece)
    return "".join(out)


def join_lines(lines, glued=()) -> str:
    out = ""
    for line in lines:
        out += line.text if id(line) in glued or not out else " " + line.text
    return out.strip()


def cut_word(before: str, after: str, words) -> bool:
    """True when a narrow column broke one word into two lines ("Trainin" + "g")."""
    head, tail = before.split(), WORD.match(after)
    if len(head) != 1 or not tail or not after[:1].islower() or not head[0][-1:].isalpha():
        return False
    a, b = head[0].casefold().lstrip("(\"'“‘"), tail[0].casefold()
    if a + b in words:
        return not (a in words and b in words)
    return bool(words) and len(b) <= 2 and a not in words and b not in words


def cell_groups(cell, words=frozenset()):
    """-> (groups of wrapped lines, ids of lines that continue a cut word)."""
    lines = merge_rows(cell["lines"])
    if not lines:
        return [], set()
    x0, x1 = cell["box"][0], cell["box"][2]
    inner = x1 - x0 - 2 * max(0, min(ln.x0 for ln in lines) - x0)  # width available for text
    groups, glued = [[lines[0]]], set()
    for prev, line in zip(lines, lines[1:]):
        start = line.text.split()[:1]
        parallel = start == groups[-1][0].text.split()[:1] and line.text[:1].isupper()  # "Yes to" / "Yes to"
        if parallel or BULLET.match(line.text) or inner - (prev.x1 - prev.x0) > line.first_w + 0.6 * line.size:
            groups.append([line])  # a real line break
            continue
        groups[-1].append(line)
        if prev.x1 - prev.x0 > 0.75 * inner and cut_word(prev.text, line.text, words):
            glued.add(id(line))
    return groups, glued


def cell_text(cell, words=frozenset()) -> str:
    groups, glued = cell_groups(cell, words)
    return " ".join(join_lines(group, glued) for group in groups).strip()


def cell_html(cell, words=frozenset()) -> str:
    """Wrapped lines are rejoined; real line breaks inside a cell are kept."""
    groups, glued = cell_groups(cell, words)
    parts = [lines_html(group, glued, words) for group in groups]
    parts += [f'<img src="../images/{name}" alt=""/>' for name in cell["imgs"]]
    return "<br/>".join(parts)


def text_em(text: str) -> float:
    """Rough width of a text in a reading font, in font sizes."""
    width = 0.0
    for ch in text:
        if ch in "ijl.,;:'!|’‘ ":
            width += 0.28
        elif ch in 'ftrI()[]/-"“”':
            width += 0.36
        elif ch in "mwMW%@&":
            width += 0.85
        elif ch >= "⺀":
            width += 1.0
        elif ch.isupper():
            width += 0.7
        else:
            width += 0.5
    return width


def cell_widths(cell, words):
    """-> (longest word, longest paragraph) of a cell, in font sizes."""
    groups, glued = cell_groups(cell, words)
    texts = [join_lines(group, glued) for group in groups]
    longest = max((text_em(w) for t in texts for w in re.split(r"\s+|(?<=[-–—])", t)), default=0.0)
    full = max((text_em(t) for t in texts), default=0.0)
    if any(line.bold for line in cell["lines"]):
        longest, full = longest * 1.08, full * 1.08
    if cell["imgs"]:
        longest, full = max(longest, 3.0), max(full, 8.0)
    return longest, full


def table_layout(table, words):
    """-> (font class, column widths, fits) of a grid for a phone screen."""
    n = table.ncols
    low, high, spanning = [0.8] * n, [0.8] * n, []
    for cell in table.cells:
        longest, full = cell_widths(cell, words)
        if cell["cs"] == 1:
            low[cell["c"]] = max(low[cell["c"]], longest)
            high[cell["c"]] = max(high[cell["c"]], full)
        else:
            spanning.append((cell["c"], cell["cs"], longest))
    # Reading fonts are often wider than the estimate. Try to leave room to spare first,
    # so that no word is broken; settle for a tight fit only when nothing else fits.
    for spare, (css, scale) in ((spare, font) for spare in (1.15, 1.0) for font in TABLE_FONTS):
        px = 16 * scale
        pad = 0.6 * px + 2
        least = [w * px * spare + pad for w in low]
        for c, cs, longest in spanning:
            lack = longest * px * spare + pad - sum(least[c:c + cs])
            if lack > 0:
                least[c:c + cs] = [w + lack / cs for w in least[c:c + cs]]
        if sum(least) <= SCREEN:
            break
    else:
        return css, least, False
    most = [max(a, min(w * px + pad, 0.7 * SCREEN)) for a, w in zip(least, high)]
    if sum(most) <= SCREEN:
        return css, [w * SCREEN / sum(most) for w in most], True
    share = (SCREEN - sum(least)) / max(sum(most) - sum(least), 1e-6)
    return css, [a + (b - a) * share for a, b in zip(least, most)], True


def is_value(text: str) -> bool:
    """A cell that holds a number or a short value, not a column name like "%1RM" or "1st Set RPE"."""
    text = text.strip()
    return bool(NUMBER.match(text)) and not re.search(r"[^\W\d_]{2,}", UNITS.sub("", text))


def table_rows(table) -> dict:
    rows = defaultdict(list)
    for cell in sorted(table.cells, key=lambda c: (c["r"], c["c"])):
        rows[cell["r"]].append(cell)
    return rows


def full_rows(table) -> set:
    """Rows with one text across the whole table: titles and section names."""
    found = set()
    for r, cells in table_rows(table).items():
        filled = [c for c in cells if c["lines"] or c["imgs"]]
        if table.ncols > 1 and len(filled) == 1 and filled[0]["cs"] == table.ncols:
            found.add(r)
    return found


def heading_rows(table, words):
    """-> (rows holding column names, rows holding titles)."""
    rows, full = table_rows(table), full_rows(table)
    first = next((r for r in range(table.nrows) if r not in full), None)
    heads = set()
    if first is not None and first < table.nrows - 1:
        texts = {r: tuple(cell_text(c, words) for c in rows[r]) for r in range(table.nrows)}
        names = [t for t in texts[first] if t]
        if names and all(len(t) <= 40 and not is_value(t) for t in names):
            below = [cell_text(c, words) for c in table.cells if c["r"] > first]
            bold = all(line.bold for c in rows[first] for line in c["lines"])
            repeats = sum(t == texts[first] for t in texts.values()) > 1
            if (table.header and first == 0) or bold or repeats or any(map(is_value, below)):
                heads = {r for r, t in texts.items() if t == texts[first]}
    lead = next((r for r in range(table.nrows) if r not in full), 0)
    titles = {r for r in full if r < lead or r + 1 in heads}
    return heads, titles


def table_html(table, mode, words=frozenset()) -> str:
    """Always fits the screen: a grid with wrapping text, or stacked rows when too wide."""
    n, rows = table.ncols, table_rows(table)
    css, widths, fits = table_layout(table, words)
    heads, titles = heading_rows(table, words)
    if mode == "auto":
        size = 16 * dict(TABLE_FONTS)[css]
        # A cell that would run for more than a screen makes a grid hard to read.
        tall = n >= 3 and any(
            cell_widths(c, words)[1] * size > 18 * (sum(widths[c["c"]:c["c"] + c["cs"]]) - 0.6 * size - 2)
            for c in table.cells)
        mode = "stack" if n >= 3 and table.nrows >= 2 and (tall or not fits) else "grid"

    if mode == "stack":
        first = min(heads, default=next((r for r in range(table.nrows) if r not in titles), 0))
        names = [cell_text(c, words) for c in rows[first]]
        labelled = bool(heads) or (table.nrows - first >= 2 and all(
            t and len(t) <= 30 and not is_value(t) for t in names))
        labels, label_rows = [""] * n, set()
        if labelled:
            label_rows = set(range(first, first + max(c["rs"] for c in rows[first])))
            for cell in (c for r in sorted(label_rows) for c in rows[r]):
                text = esc(cell_text(cell, words))
                for k in range(cell["c"], min(n, cell["c"] + cell["cs"])):
                    if text and text not in labels[k]:
                        labels[k] = f"{labels[k]} – {text}" if labels[k] else text
        out = []
        for r in range(table.nrows):
            if r in titles:
                out.append('<p class="caption">' + "".join(cell_html(c, words) for c in rows[r]) + "</p>")
                continue
            if r in label_rows or r in heads:
                continue
            items = []
            for cell in rows[r]:
                value, label = cell_html(cell, words), labels[cell["c"]]
                if value:
                    items.append(f"<p><b>{label}:</b> {value}</p>" if label else f"<p>{value}</p>")
            if items:
                out.append('<div class="record">' + "".join(items) + "</div>")
        return "\n".join(out)

    cols = "".join(f'<col style="width:{100 * w / sum(widths):.1f}%"/>' for w in widths)
    starts, covered = defaultdict(dict), set()
    for cell in (c for r in sorted(rows) for c in rows[r]):
        if (cell["r"], cell["c"]) in covered:
            continue
        covered |= {(r, k) for r in range(cell["r"], cell["r"] + cell["rs"])
                    for k in range(cell["c"], cell["c"] + cell["cs"])}
        starts[cell["r"]][cell["c"]] = cell
    lines = []
    for r in range(table.nrows):
        out, k = [], 0
        tag = "th" if r in heads or r in titles else "td"
        while k < n:
            cell = starts[r].get(k)
            if cell:
                span = f' colspan="{cell["cs"]}"' if cell["cs"] > 1 else ""
                if cell["rs"] > 1:
                    span += f' rowspan="{cell["rs"]}"'
                out.append(f"<{tag}{span}>{cell_html(cell, words)}</{tag}>")
                k += cell["cs"]
            else:
                if (r, k) not in covered:
                    out.append(f"<{tag}></{tag}>")
                k += 1
        lines.append("<tr>" + "".join(out) + "</tr>")
    return f'<table class="{css}"><colgroup>{cols}</colgroup><tbody>\n' + "\n".join(lines) + "\n</tbody></table>"


def make_table(cells):
    """A table made from some cells of a bigger one, with its own rows and columns."""
    cells = [dict(c) for c in cells]
    xs = cluster_values([c["box"][0] for c in cells] + [c["box"][2] for c in cells])
    ys = cluster_values([c["box"][1] for c in cells] + [c["box"][3] for c in cells])
    near = lambda vals, v: min(range(len(vals)), key=lambda i: abs(vals[i] - v))
    for c in cells:
        x0, y0, x1, y1 = c["box"]
        c["c"], c["r"] = near(xs, x0), near(ys, y0)
        c["cs"], c["rs"] = max(1, near(xs, x1) - c["c"]), max(1, near(ys, y1) - c["r"])
    used = sorted({c["r"] for c in cells if c["lines"] or c["imgs"]})  # drop empty rows
    if len(xs) < 2 or not used:
        return None
    kept = []
    for c in cells:
        covered = [i for i, r in enumerate(used) if c["r"] <= r < c["r"] + c["rs"]]
        if covered:
            kept.append(dict(c, r=covered[0], rs=len(covered)))
    box = (xs[0], min(c["box"][1] for c in kept), xs[-1], max(c["box"][3] for c in kept))
    return Table(box, xs, len(used), kept)


def repeated_columns(table):
    """Where column names repeat across a row, as in two tables printed side by side.

    -> (names, x of each further copy, left edge of the first copy, shared first column?)
    """
    for cells in table_rows(table).values():
        filled = [(c, norm(cell_text(c))) for c in cells]
        filled = [(c, t) for c, t in filled if t]
        for shared in (0, 1):  # a first column of row names used by every copy
            part = filled[shared:]
            keys = [t for _, t in part]
            for copies in (2, 3):
                size = len(keys) // copies
                if (size >= 2 and len(keys) == size * copies and keys == keys[:size] * copies
                        and len(set(keys[:size])) > 1 and not any(k.isdigit() for k in keys)):
                    cuts = [part[i * size][0]["box"][0] for i in range(1, copies)]
                    return keys[:size], cuts, part[0][0]["box"][0], bool(shared)
    return None


def split_side_by_side(table):
    """Tables printed next to each other (Day 1 | Day 2) -> one table per section, in
    reading order. None when the table is not built like that."""
    found = repeated_columns(table)
    if not found:
        return None
    names, cuts, start, shared = found
    titles, sides = [], [[] for _ in range(len(cuts) + 1)]
    for cell in table.cells:
        x0, x1 = cell["box"][0], cell["box"][2]
        if cell["cs"] == table.ncols:
            titles.append(cell)  # a title over everything
        elif any(x0 < cut - 3 and x1 > cut + 3 for cut in cuts):
            if cell["lines"] or cell["imgs"]:
                return None
        elif shared and x1 <= start + 3:
            for side in sides:
                side.append(cell)
        else:
            sides[sum((x0 + x1) / 2 > cut for cut in cuts)].append(cell)

    sections = []
    for side in sides:
        part = make_table(side) if side else None
        if not part:
            return None
        rows, full = table_rows(part), full_rows(part)
        begin = []
        for r in range(part.nrows):
            keys = [norm(cell_text(c)) for c in rows[r]]
            if [k for k in keys if k][int(shared):] == names:
                begin.append(r - 1 if r - 1 in full else r)
        edges = [0, *begin[1:], part.nrows]
        pieces = [make_table([c for c in part.cells if a <= c["r"] < b]) for a, b in zip(edges, edges[1:]) if a < b]
        sections.append([p for p in pieces if p])
    ordered = [side[i] for i in range(max(map(len, sections))) for side in sections if i < len(side)]
    if titles:  # keep a title that spans both halves above the first part
        first = ordered[0]
        for c in first.cells:
            c["r"] += 1
        top = titles[0]
        first.cells.insert(0, dict(top, r=0, c=0, rs=1, cs=first.ncols))
        first.nrows += 1
    return ordered


def unfold(table, words):
    """Side-by-side tables that cannot fit the screen are shown one after the other."""
    if table_layout(table, words)[2]:
        return [table]
    return split_side_by_side(table) or [table]


def join_split_tables(blocks, pages):
    """A table that continues on the next page becomes one table again."""
    out = []
    for block in blocks:
        prev = out[-1] if out else None
        if block.kind == "table" and prev and prev.kind == "table":
            a, b = prev.obj, block.obj
            page, bottom = a.end
            head = lambda t: [cell_text(c) for c in t.cells if c["r"] == 0]
            new_title = 0 in full_rows(b) and head(a) != head(b)
            if (block.page == page + 1 and a.ncols == b.ncols and not new_title
                    and bottom > 0.7 * pages[page].height and b.bbox[1] < 0.3 * pages[block.page].height
                    and all(abs((x - a.bounds[0]) - (y - b.bounds[0])) < 8 for x, y in zip(a.bounds, b.bounds))):
                skip = 1 if head(a) == head(b) else 0  # repeated header row
                a.cells += [dict(c, r=c["r"] + a.nrows - skip) for c in b.cells if c["r"] >= skip]
                a.nrows += b.nrows - skip
                a.end = b.end
                continue
        out.append(block)
    return out


def join_split_boxes(blocks, pages, body):
    """A box that continues on the next page becomes one box again, and so does its sentence."""
    out = []
    for block in blocks:
        prev = out[-1] if out else None
        if (block.kind == "box" and prev and prev.kind == "box" and block.page == prev.last_page + 1
                and prev.cut_bottom and block.cut_top
                and prev.last_bottom > 0.75 * pages[prev.last_page].height
                and block.bbox[1] < 0.15 * pages[block.page].height
                and abs((prev.bbox[2] - prev.bbox[0]) - (block.bbox[2] - block.bbox[0])) < 4):
            rest = list(block.obj)
            a, b = prev.obj[-1] if prev.obj else None, rest[0] if rest else None
            if a and b and a.kind == b.kind == "p":
                text = a.text.rstrip()
                if text.count("[") > text.count("]") or (prev.room < 1.5 * body and not END_PUNCT.search(text)):
                    a.lines = a.lines + rest.pop(0).lines
            prev.obj = prev.obj + rest
            prev.anchors += block.anchors
            prev.cut_bottom, prev.room = block.cut_bottom, block.room
            prev.last_page, prev.last_bottom = block.last_page, block.last_bottom
            continue
        if (block.kind == "p" and prev and prev.kind == "box" and prev.obj and prev.obj[-1].kind == "p"
                and block.page == prev.last_page + 1 and block.top < 0.15 * pages[block.page].height):
            # the last few words of a box can be too short to be seen as a box of their own
            head, tail = prev.obj[-1].text, block.text.rstrip()
            if head.count("[") > head.count("]") and tail.count("]") > tail.count("[") and tail[-1:] in "]”":
                prev.obj[-1].lines = prev.obj[-1].lines + block.lines
                prev.anchors += block.anchors
                prev.cut_bottom, prev.last_page = False, block.page
                continue
        out.append(block)
    return out


# ---------------------------------------------------------------- table of contents
def apply_toc(blocks, entries):
    """Link each entry to its place in the book; matching text becomes a bold heading."""
    toc, inserts, merged, used, cursor = [], defaultdict(list), set(), set(), 0
    for n, (level, title, page, y) in enumerate(entries):
        key, anchor = norm(title), f"toc{n}"
        start = None
        if page is None:
            candidates = range(cursor, len(blocks))
        else:
            start = next((i for i, b in enumerate(blocks)
                          if b.page > page or (b.page == page and (y is None or b.top >= y - 40))),
                         len(blocks) - 1)
            candidates = range(max(start, 0), min(start + 14, len(blocks)))
        match = None
        for i in candidates:
            block = blocks[i]
            if page is not None and block.page > page:
                break
            if not key or block.kind not in ("p", "h") or i in used or i in merged:
                continue
            text = norm(block.text)
            if not text or len(text) > len(key) + 20:
                continue
            if (text == key
                    or (block.kind == "h" and (text.startswith(key) or (len(text) >= 4 and text in key)))
                    or (len(text) >= 4 and key.endswith(text) and 2 * len(text) >= len(key))):
                match = i
            elif (len(text) >= 2 and key.startswith(text) and i + 1 < len(blocks)
                  and blocks[i + 1].kind in ("p", "h") and norm(block.text + blocks[i + 1].text) == key):
                match = i
            if match is not None:
                # "Chapter 1" and its subtitle on two lines form one title
                if (i + 1 < len(blocks) and blocks[i + 1].kind in ("p", "h") and text != key
                        and norm(block.text + blocks[i + 1].text) == key):
                    block.lines = block.lines + blocks[i + 1].lines
                    merged.add(i + 1)
                break
        if match is not None:
            block = blocks[match]
            block.kind, block.level = "h", min(level, 4)
            block.anchors.append((anchor, level))
            used.add(match)
            cursor = match + 1
        elif page is not None and blocks:
            block = blocks[start]
            if block.kind == "p" and not GENERIC_TITLE.match(title):
                inserts[start].append(Block("h", block.page, block.top, level=min(level, 4),
                                            title=title, anchors=[(anchor, level)]))
            else:
                block.anchors.append((anchor, level))
            cursor = start
        else:
            continue
        toc.append((level, title, anchor))
    out = []
    for i, block in enumerate(blocks):
        out += inserts.get(i, [])
        if i not in merged:
            out.append(block)
    return toc, out


def toc_from_headings(blocks):
    picked = [b for b in blocks if b.kind == "h" and (b.level <= 2 or CHAPTER.match(b.text))]
    if len(picked) < 2:
        picked = [b for b in blocks if b.kind == "h"]
    if len(picked) < 2:
        return []
    levels = sorted({b.level for b in picked})
    toc = []
    for n, block in enumerate(picked):
        level, anchor = min(3, levels.index(block.level) + 1), f"head{n}"
        block.anchors.append((anchor, level))
        toc.append((level, " ".join(block.text.split()), anchor))
    return toc


def toc_by_pages(blocks, total, step=20):
    toc, done = [], -1
    for block in blocks:
        group = block.page // step
        if group > done:
            done, anchor = group, f"part{group}"
            block.anchors.append((anchor, 1))
            toc.append((1, f"Pages {group * step + 1}-{min(total, (group + 1) * step)}", anchor))
    return toc


# ---------------------------------------------------------------- EPUB writing
CSS = """
body { margin: 0 3%; padding: 0; line-height: 1.5; overflow-wrap: break-word; word-wrap: break-word; }
p { margin: 0 0 0.7em 0; text-indent: 0; }
p.center { text-align: center; }
p.right { text-align: right; }
p.item { padding-left: 1.2em; text-indent: -1.2em; }
h1, h2, h3, h4 { font-weight: bold; text-align: center; line-height: 1.3; margin: 1.2em 0 0.8em;
                 page-break-after: avoid; break-after: avoid; }
h1 { font-size: 1.5em; } h2 { font-size: 1.3em; } h3 { font-size: 1.15em; } h4 { font-size: 1em; }
b, th { font-weight: bold; }
img { max-width: 100%; }
.figure { margin: 0.8em 0; text-align: center; page-break-inside: avoid; break-inside: avoid; }
.figure.left { text-align: left; }
.figure.right { text-align: right; }
.figure img { width: auto; height: auto; max-height: 92vh; }
.figure.full { margin: 0; page-break-before: always; break-before: page;
               page-break-after: always; break-after: page; }
img.inline { height: 1em; width: auto; vertical-align: middle; }
table { width: 100%; max-width: 100%; table-layout: fixed; border-collapse: collapse; margin: 0.8em 0; }
th, td { border: 1px solid #888; padding: 0.2em 0.3em; vertical-align: top; text-align: left;
         word-wrap: break-word; overflow-wrap: break-word; word-break: break-word; }
td img, th img { max-width: 100%; height: auto; }
table.t3 { font-size: 0.9em; } table.t5 { font-size: 0.8em; } table.t9 { font-size: 0.68em; }
.record { border: 1px solid #888; padding: 0.4em 0.6em; margin: 0.6em 0;
          page-break-inside: avoid; break-inside: avoid; }
.record p { margin: 0.15em 0; }
p.caption { margin: 1em 0 0.3em; font-weight: bold; }
.box { border: 1px solid #888; border-radius: 0.3em; padding: 0.5em 0.8em; margin: 0.8em 0; }
.box p { margin: 0.2em 0; }
nav ol { list-style-type: none; margin: 0; padding: 0; }
nav ol ol { padding-left: 1.3em; }
nav li { margin: 0.55em 0; line-height: 1.35; }
nav a { text-decoration: none; }
nav > ol > li > a { font-weight: bold; }
"""

CONTAINER = """<?xml version="1.0" encoding="utf-8"?>
<container version="1.0" xmlns="urn:oasis:names:tc:opendocument:xmlns:container">
<rootfiles><rootfile full-path="OEBPS/content.opf" media-type="application/oebps-package+xml"/></rootfiles>
</container>"""


def block_html(block, table_mode, words=frozenset()) -> str:
    marks = "".join(f'<div id="{a}"></div>' for a, _ in block.anchors)
    if block.kind == "h":
        if not block.lines:
            inner = esc(block.title)
        elif len(block.lines) > 1 and CHAPTER.match(block.lines[0].text) and len(block.lines[0].text) < 25:
            inner = lines_html(block.lines[:1]) + "<br/>" + lines_html(block.lines[1:], words=words)
        else:
            inner = lines_html(block.lines, words=words)
        inner = inner.replace("<b>", "").replace("</b>", "")
        return f"{marks}<h{block.level}><b>{inner}</b></h{block.level}>"
    if block.kind == "p":
        cls = block.align or ("item" if BULLET.match(block.text) else "")
        attr = f' class="{cls}"' if cls else ""
        return f"{marks}<p{attr}>{lines_html(block.lines, words=words)}</p>"
    if block.kind == "img":
        o = block.obj
        cls = f'figure {o["align"]}' + (" full" if o["full"] else "")
        return (f'{marks}<div class="{cls}"><img src="../images/{o["name"]}" alt="" '
                f'style="max-width:{o["percent"]}%"/></div>')
    if block.kind == "box":
        inner = "".join(block_html(b, table_mode, words) for b in block.obj)
        return f'{marks}<div class="box">{inner}</div>'
    return marks + table_html(block.obj, table_mode, words)


def split_chapters(blocks):
    """One XHTML file per chapter, so that each chapter starts on a new screen."""
    levels = [lv for b in blocks for _, lv in b.anchors]
    split_at = 1 if levels.count(1) >= 3 else 2
    chapters, size = [[]], 0
    for block in blocks:
        starts = any(lv <= split_at for _, lv in block.anchors)
        if chapters[-1] and (starts or (size > 80000 and block.kind in ("p", "h"))):
            chapters.append([])
            size = 0
        chapters[-1].append(block)
        size += len(block.text) + 50
    return [c for c in chapters if c]


def xhtml(title, body, lang, css="../style.css") -> str:
    return (f'<?xml version="1.0" encoding="utf-8"?>\n<!DOCTYPE html>\n'
            f'<html xmlns="http://www.w3.org/1999/xhtml" xmlns:epub="http://www.idpf.org/2007/ops" '
            f'xml:lang="{lang}" lang="{lang}">\n<head><meta charset="utf-8"/><title>{esc(title)}</title>'
            f'<link rel="stylesheet" type="text/css" href="{css}"/></head>\n<body>\n{body}\n</body>\n</html>')


def toc_tree(links):
    root, stack = [], []
    stack.append((0, root))
    for level, title, href in links:
        while stack[-1][0] >= level:
            stack.pop()
        node = (title, href, [])
        stack[-1][1].append(node)
        stack.append((level, node[2]))
    return root


def nav_list(nodes) -> str:
    items = "".join(f'<li><a href="{href}">{esc(title)}</a>{nav_list(kids) if kids else ""}</li>\n'
                    for title, href, kids in nodes)
    return f"<ol>\n{items}</ol>"


def ncx_xml(tree, uid, title) -> str:
    """EPUB 2 table of contents, for older reading apps."""
    order, counter = {}, [0]

    def points(nodes):
        out = []
        for label, href, kids in nodes:
            counter[0] += 1
            number = order.setdefault(href, len(order) + 1)  # same target, same number
            out.append(f'<navPoint id="n{counter[0]}" playOrder="{number}">'
                       f"<navLabel><text>{esc(label)}</text></navLabel>"
                       f'<content src="{href}"/>{points(kids)}</navPoint>\n')
        return "".join(out)

    return ('<?xml version="1.0" encoding="utf-8"?>\n'
            '<ncx xmlns="http://www.daisy.org/z3986/2005/ncx/" version="2005-1">\n'
            f'<head><meta name="dtb:uid" content="{uid}"/></head>\n'
            f"<docTitle><text>{esc(title)}</text></docTitle>\n<navMap>\n{points(tree)}</navMap>\n</ncx>")


def write_epub(title, author, lang, documents, links, images, cover, show_cover=True) -> bytes:
    """documents: [(file, body html)]; links: [(level, title, href)]; images: {file: bytes}."""
    uid = f"urn:uuid:{uuid.uuid4()}"
    manifest = ['<item id="nav" href="nav.xhtml" media-type="application/xhtml+xml" properties="nav"/>',
                '<item id="ncx" href="toc.ncx" media-type="application/x-dtbncx+xml"/>',
                '<item id="css" href="style.css" media-type="text/css"/>']
    spine, files = [], {}
    if cover and show_cover:
        manifest.append('<item id="coverpage" href="text/cover.xhtml" media-type="application/xhtml+xml"/>')
        spine.append('<itemref idref="coverpage"/>')
        files["OEBPS/text/cover.xhtml"] = xhtml(
            "Cover", f'<div class="figure full"><img src="../images/{cover}" alt="Cover"/></div>', lang)
    spine.append('<itemref idref="nav"/>')
    for n, (name, body) in enumerate(documents):
        manifest.append(f'<item id="c{n}" href="text/{name}" media-type="application/xhtml+xml"/>')
        spine.append(f'<itemref idref="c{n}"/>')
        files[f"OEBPS/text/{name}"] = xhtml(title, body, lang)
    for n, (name, data) in enumerate(images.items()):
        kind = "image/png" if name.endswith(".png") else "image/jpeg"
        prop = ' properties="cover-image"' if name == cover else ""
        item_id = "cover-image" if name == cover else f"i{n}"
        manifest.append(f'<item id="{item_id}" href="images/{name}" media-type="{kind}"{prop}/>')
        files[f"OEBPS/images/{name}"] = data

    tree = toc_tree(links)
    nav = f'<nav epub:type="toc" id="toc">\n<h2><b>Contents</b></h2>\n{nav_list(tree)}\n</nav>'
    files["OEBPS/nav.xhtml"] = xhtml("Contents", nav, lang, css="style.css")
    files["OEBPS/toc.ncx"] = ncx_xml(tree, uid, title)
    files["OEBPS/style.css"] = CSS
    modified = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    creator = f"<dc:creator>{esc(author)}</dc:creator>" if author else ""
    cover_meta = '<meta name="cover" content="cover-image"/>' if cover else ""
    files["OEBPS/content.opf"] = (
        '<?xml version="1.0" encoding="utf-8"?>\n'
        '<package xmlns="http://www.idpf.org/2007/opf" version="3.0" unique-identifier="bookid">\n'
        '<metadata xmlns:dc="http://purl.org/dc/elements/1.1/">\n'
        f'<dc:identifier id="bookid">{uid}</dc:identifier><dc:title>{esc(title)}</dc:title>'
        f"<dc:language>{lang}</dc:language>{creator}\n"
        f'<meta property="dcterms:modified">{modified}</meta>{cover_meta}\n</metadata>\n'
        "<manifest>\n" + "\n".join(manifest) + "\n</manifest>\n"
        '<spine toc="ncx">\n' + "\n".join(spine) + "\n</spine>\n</package>")

    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, "w", zipfile.ZIP_DEFLATED) as book:
        book.writestr("mimetype", "application/epub+zip", compress_type=zipfile.ZIP_STORED)
        book.writestr("META-INF/container.xml", CONTAINER)
        for name, content in files.items():
            stored = name.endswith((".jpg", ".png"))
            book.writestr(name, content, compress_type=zipfile.ZIP_STORED if stored else None)
    return buffer.getvalue()


# ---------------------------------------------------------------- conversion
def text_length(page) -> int:
    """How many letters a page holds, in its text and in its tables."""
    return (sum(len(ln.text) for ln in page.lines)
            + sum(len(ln.text) for t in page.tables for c in t.cells for ln in c["lines"]))


def convert(data, password="", title="Book", author="", lang="en", use_cover=True,
            strip_repeats=True, clean_toc=True, table_mode="auto", max_px=1600,
            progress=lambda fraction, text: None):
    """PDF bytes -> (EPUB bytes, report)."""
    lang = re.sub(r"[^A-Za-z-]", "", lang) or "en"
    title = clean(title).strip() or "Book"
    author = clean(author).strip()
    doc = pdfium.PdfDocument(data, password=password or None)
    try:
        pages = extract_pages(data, password, doc, progress)
        if not pages:
            raise ValueError("This PDF has no pages.")
        body = body_size(pages)
        if strip_repeats:
            remove_headers_footers(pages, body)
            remove_decorations(pages)
        attach_labels(pages, body)
        mark_split_images(pages)
        edges, pitch = content_edges(pages, body), line_pitch(pages, body)
        set_line_pitch(pages, body)
        contents = contents_pages(pages)
        outline, printed = bookmarks(doc), toc_from_contents(pages, contents)

        renderer = Renderer(doc, max_px)
        cover, show_cover, skip = None, False, set(contents) if clean_toc else set()
        if use_cover:
            first = pages[0]
            cover = renderer.save(renderer.render(0, (0, 0, first.width, first.height), 200))
            # A text page is only used as the library thumbnail, so it is not shown twice.
            show_cover = text_length(first) < 200
            if show_cover and len(pages) > 1:
                skip.add(0)  # already shown as the cover

        words = vocabulary(pages)
        flow = Flow(body, pitch)
        flow.words = words
        for i, page in enumerate(pages):
            progress(0.7 + 0.25 * i / len(pages), f"Building page {i + 1} of {len(pages)}")
            if i in skip:
                flow.close()
                continue
            left, right = page_edges(edges, i, page)
            safe_page_blocks(flow, renderer, i, page, left, right, body, table_mode)
        flow.close()
        blocks = join_split_boxes(join_split_tables(flow.blocks, pages), pages, body)

        progress(0.96, "Writing the EPUB")
        useful = [e for e in outline if not GENERIC_TITLE.match(e[1])]
        source, entries = "PDF bookmarks", outline if useful else []
        if len(printed) >= 2 and (len(useful) < 2 or len(printed) >= max(6, 3 * len(useful))):
            source, entries = "printed contents page", printed
        if show_cover:
            entries = [e for e in entries if norm(e[1]) != "cover"]
        if clean_toc:  # the printed contents page is replaced by the clickable one
            entries = [e for e in entries if norm(e[1]) not in CONTENTS_WORDS]
        toc, blocks = apply_toc(blocks, entries)
        if len(toc) < 2:
            source, toc = "headings found in the text", toc_from_headings(blocks)
        if len(toc) < 2:
            source, toc = "page groups (no headings found)", toc_by_pages(blocks, len(pages))

        documents, places = [], {}
        for n, chapter in enumerate(split_chapters(blocks)):
            name = f"ch{n + 1:03d}.xhtml"
            for block in chapter:
                for anchor, _ in block.anchors:
                    places[anchor] = f"text/{name}#{anchor}"
            documents.append((name, "\n".join(block_html(b, table_mode, words) for b in chapter)))
        if not documents:
            documents = [("ch001.xhtml", "<p></p>")]
        links = [(level, name, places[a]) for level, name, a in toc if a in places]
        if not links:
            links = [(1, title, f"text/{documents[0][0]}")]
        epub = write_epub(title, author, lang, documents, links, renderer.files, cover, show_cover)
        report = {
            "pages": len(pages),
            "chapters": len(documents),
            "images": sum(b.kind == "img" for b in blocks),
            "tables": sum(b.kind == "table" for b in blocks),
            "toc": links,
            "toc_source": source,
            "problems": [(i + 1, p.problem) for i, p in enumerate(pages) if p.problem],
            "no_text": sum(len(l.text) for p in pages for l in p.lines) < 20 * len(pages),
        }
        progress(1.0, "Done")
        return epub, report
    finally:
        doc.close()


# ---------------------------------------------------------------- Streamlit UI
SITE_PREFIX = re.compile(r"^(?:www\.)?[a-z0-9-]+\.(?:com|net|org|info|co|io|me|to|ru|id|cc|ws|xyz)[-_ ]+", re.I)
FILE_HASH = re.compile(r"[-_ ]*(?:pr[-_])?[0-9a-f]{24,}$", re.I)
SMALL_WORDS = {"a", "an", "and", "as", "at", "by", "for", "in", "of", "on", "or", "the", "to", "vs"}


def title_from_filename(stem: str):
    """'site.info-the-big-book-by-jane-doe-pr_3fa9...' -> ('The Big Book', 'Jane Doe')."""
    name = SITE_PREFIX.sub("", FILE_HASH.sub("", stem))
    name = " ".join(re.sub(r"[-_]+", " ", name).split())
    author = ""
    found = re.search(r"^(.+?)\s+by\s+([^\W\d_]+(?:\s+[^\W\d_]+){0,3})$", name, re.I)
    if found:
        name, author = found.group(1), found.group(2)

    def tidy(text):
        if text != text.lower():
            return text  # already written with capitals
        words = text.split()
        return " ".join(w if 0 < i < len(words) - 1 and w in SMALL_WORDS else w.capitalize()
                        for i, w in enumerate(words))
    return tidy(name) or stem, tidy(author)


TABLE_MODES = {"auto": "Auto (stack very wide tables)", "grid": "Always a table",
               "stack": "Always stacked rows", "image": "Picture of the table"}


@st.cache_resource
def conversion_lock():
    return threading.Lock()  # PDFium cannot run two conversions at once


def main():
    st.set_page_config(page_title="PDF to EPUB", page_icon="📚")
    st.title("📚 PDF to EPUB")
    upload = st.file_uploader("Choose a PDF", type=["pdf"])
    if not upload:
        return
    data = upload.getvalue()

    def read_metadata(password=None):
        with conversion_lock():
            doc = pdfium.PdfDocument(data, password=password)
            try:
                return doc.get_metadata_dict()
            finally:
                doc.close()

    password = ""
    try:
        meta = read_metadata()
    except Exception as error:
        if "password" not in str(error).lower():
            st.error(f"Could not open this PDF: {error}")
            return
        password = st.text_input("This PDF is locked. Password:", type="password")
        if not password:
            return
        try:
            meta = read_metadata(password)
        except Exception:
            st.error("Wrong password.")
            return

    stem = re.sub(r"\.pdf$", "", upload.name, flags=re.I)
    junk = re.compile(r"\s*(untitled|anonymous|unknown|microsoft word - .*)?\s*", re.I)
    guess = lambda key, fallback: fallback if junk.fullmatch(meta.get(key) or "") else meta[key]
    stem_title, stem_author = title_from_filename(stem)
    title = st.text_input("Book title", value=guess("Title", stem_title))
    author = st.text_input("Author", value=guess("Author", stem_author))
    with st.expander("Options"):
        table_mode = st.selectbox("Tables", list(TABLE_MODES), format_func=TABLE_MODES.get)
        use_cover = st.checkbox("Use page 1 as the cover", value=True)
        strip_repeats = st.checkbox("Remove page headers, footers and page numbers", value=True)
        clean_toc = st.checkbox("Replace the printed contents page with a clickable one", value=True)
        max_px = st.select_slider("Largest image side (pixels)", options=[1200, 1600, 2000], value=1600)
        lang = st.text_input("Language code", value="en")

    settings = dict(title=title, author=author, lang=lang, use_cover=use_cover, strip_repeats=strip_repeats,
                    clean_toc=clean_toc, table_mode=table_mode, max_px=max_px)
    signature = (upload.name, len(data), tuple(settings.values()))
    if st.button("Convert to EPUB", type="primary"):
        bar = st.progress(0.0, text="Starting...")
        try:
            with conversion_lock():
                epub, report = convert(data, password=password,
                                       progress=lambda f, t: bar.progress(min(f, 1.0), text=t), **settings)
            st.session_state["result"] = (signature, epub, report)
        except Exception as error:
            st.error("Conversion failed. Please send a screenshot of the details below.")
            st.exception(error)
        bar.empty()

    result = st.session_state.get("result")
    if not result or result[0] != signature:
        return
    _, epub, report = result
    st.success(f"Done: {report['pages']} pages, {report['chapters']} chapters, "
               f"{report['images']} images, {report['tables']} tables.")
    if report["problems"]:
        number, reason = report["problems"][0]
        st.warning(f"{len(report['problems'])} page(s) could not be read normally and were kept as pictures. "
                   f"First one: page {number}, {reason}")
    if report["no_text"]:
        st.warning("This PDF has little or no selectable text (probably a scan), "
                   "so its pages are kept mostly as pictures.")
    filename = re.sub(r'[\\/:*?"<>|]+', " ", title).strip() or "book"
    st.download_button("⬇️ Download EPUB", data=epub, file_name=f"{filename}.epub",
                       mime="application/epub+zip")
    with st.expander(f"Table of contents ({len(report['toc'])} entries, from {report['toc_source']})"):
        st.text("\n".join("    " * (level - 1) + name for level, name, _ in report["toc"]))


if __name__ == "__main__":
    main()
