#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
waterwalk_fixture_check.py

Independent check of a formal specification of the puzz.link rules of
Water Walk (pzprjs id "waterwalk") against the engine's own test fixtures.

Nothing from pzprjs is executed.  This file contains
  1. a decoder for the engine's "pzprv3" text format for this id, written from
     the engine's FileIO code (src/pzpr/parser.js, src/puzzle/FileData.js,
     src/variety-common/FileData.js, src/variety/icewalk.js, commit 028ca1e);
  2. two independent implementations of the specification in waterwalk.md:
       a. engine_order_codes(): the engine's checklist, check by check, in the
          engine's order, each returning the engine's failure code;
       b. spec_valid(): the declarative conditions V1..V7 of the specification
          (walks the loop and measures runs of equal terrain);
  3. the fixture comparison: for every entry of the engine's
     test/script/waterwalk.js the first failing check of (a) must equal the
     expected code (None = accepted), and (b) must say "valid" exactly for the
     accepted entries.

Usage (standard library only):
    python3 -I waterwalk_fixture_check.py [path/to/test_script/waterwalk.js]
        one line per fixture and a final summary; exit status 0 iff all agree
    python3 -I waterwalk_fixture_check.py --selftest
        exhaustive cross-check of (a) against (b) on small boards, and of the
        solver used by --published against brute force
    python3 -I waterwalk_fixture_check.py --extras
        edge-case demonstrations and the example of arXiv:2510.21938 (Fig. 6)
    python3 -I waterwalk_fixture_check.py --published
        decodes the inventor's two published puzz.link puzzles and the
        engine's sample puzzle and counts their solutions under this
        specification (can take a minute or two)

The fixtures are read from the engine's test file when it can be found
(default: ../../references/pzprjs_excerpts/test_script/waterwalk.js relative to
this script).  A verbatim copy is embedded so that the script also runs alone;
if both are available they are compared and the file is used.
"""

import os
import re
import sys

# ---------------------------------------------------------------------------
# Embedded verbatim copy of the failcheck entries of
# pzprjs test/script/waterwalk.js (commit 028ca1e): (expected code, board).
# ---------------------------------------------------------------------------
_B = "pzprv3/waterwalk/5/5/5 . # # 6 /. . # # . /. . . . . /. # # 3 . /. # # . 6 /"
EMBEDDED_FIXTURES = [
    ("lnBranch", _B + "0 1 0 0 0 0 /0 1 0 0 0 0 /0 0 0 0 0 0 /0 0 0 0 0 0 /0 0 0 0 0 0 /0 0 0 0 0 /1 0 0 0 0 /1 0 0 0 0 /0 0 0 0 0 /0 0 0 0 0 /0 0 0 0 0 /"),
    ("lnCross", _B + "0 1 0 0 0 0 /0 0 0 0 0 0 /0 0 1 1 0 0 /0 0 0 1 1 0 /0 0 0 0 0 0 /0 0 0 0 0 /0 1 0 0 0 /0 1 1 0 0 /0 0 1 0 1 /0 0 0 0 0 /0 0 0 0 0 /"),
    ("lnCross", _B + "0 0 0 0 0 0 /0 0 0 0 0 0 /0 0 0 1 0 0 /0 0 1 1 0 0 /0 0 0 1 1 0 /0 0 0 0 0 /0 0 0 0 0 /0 0 0 0 1 /0 1 1 1 1 /0 0 1 0 1 /0 0 0 0 0 /"),
    ("bkSizeGt2", _B + "0 1 1 1 0 0 /0 0 0 0 1 0 /0 0 0 0 0 0 /0 0 0 0 0 0 /0 0 0 0 1 0 /0 0 0 0 0 /1 0 0 1 0 /1 0 0 0 1 /1 0 0 0 1 /0 0 0 0 1 /0 0 0 0 0 /"),
    ("bkSizeLt", _B + "0 1 1 0 0 0 /0 1 1 0 0 0 /0 0 0 0 0 0 /0 0 0 0 0 0 /0 0 0 0 0 0 /0 0 0 0 0 /1 0 0 0 0 /0 0 1 0 0 /0 0 0 0 0 /0 0 0 0 0 /0 0 0 0 0 /"),
    ("bkSizeGt", _B + "0 0 0 0 0 0 /0 0 0 0 0 0 /0 0 1 1 0 0 /0 0 0 0 0 0 /0 0 0 0 0 0 /0 0 0 0 0 /0 0 0 0 0 /0 0 0 0 0 /0 0 0 1 0 /0 0 0 0 0 /0 0 0 0 0 /"),
    ("lnPlLoop", "pzprv3/waterwalk/5/5/5 . # # . /. . # # . /. . . . . /. # # 3 . /. # # . 6 /0 1 1 0 1 0 /0 0 0 0 0 0 /0 1 0 0 1 0 /0 0 1 0 0 0 /0 0 0 0 0 0 /0 0 0 0 0 /1 0 1 1 1 /1 0 1 1 1 /0 1 1 0 0 /0 0 0 0 0 /0 0 0 0 0 /"),
    ("lnIsolate", _B + "0 1 1 0 0 0 /0 0 1 0 0 0 /0 0 0 0 0 0 /0 1 0 0 0 0 /0 0 0 0 0 0 /0 0 0 0 0 /1 0 1 0 0 /1 1 0 0 0 /1 1 0 0 0 /0 0 0 0 0 /0 0 0 0 0 /"),
    ("lnDeadEnd", _B + "0 1 1 1 1 0 /0 0 0 0 0 0 /0 0 0 1 0 0 /0 1 0 1 0 0 /0 0 0 1 1 0 /0 0 0 0 0 /1 0 0 0 1 /1 0 0 0 1 /1 0 0 1 1 /0 0 1 0 1 /0 0 0 0 0 /"),
    (None, _B + "0 1 1 1 1 0 /0 0 1 0 0 0 /0 0 0 1 0 0 /0 1 0 1 0 0 /0 0 0 1 1 0 /0 0 0 0 0 /1 0 0 0 1 /1 1 1 0 1 /1 1 0 1 1 /0 0 1 0 1 /0 0 0 0 0 /"),
]
# "inputs" entry of the same test file (expected output of the encoder after
# painting two water cells on a new 2x2 board); used only as a format check.
EMBEDDED_INPUT_RESULT = "pzprv3/waterwalk/2/2/# # /. . /0 0 0 /0 0 0 /0 0 /0 0 /0 0 /"

# The engine's checklist for pid "waterwalk" after makeCheckList() has dropped
# the "@otherpid" items (src/variety/icewalk.js:751-774, src/puzzle/Answer.js:26-66).
CHECKLIST = [
    ("checkLineExist", "brNoLine"),
    ("checkBranchLine", "lnBranch"),
    ("checkCrossLine", "lnCross"),
    ("checkWaterWalk", "bkSizeGt2"),
    ("checkLessWalk", "bkSizeLt"),
    ("checkOverWalk", "bkSizeGt"),
    ("checkOneLoop", "lnPlLoop"),
    ("checkNoLineOnNum", "lnIsolate"),
    ("checkNoLineIfVariant", "ceNoLine"),
    ("checkDeadendLine", "lnDeadEnd"),
]

# The same list as it stands in the build that puzz.link served on 18 Nov 2026
# (https://puzz.link/js/pzpr-variety/icewalk.js, banner "pzpr.js v0fdc47e4...",
# i.e. robx/pzprjs commit 0fdc47e4 of 1 Jan 2024): the two items below were
# added to the repository later (commits 6daf8d8c of 12 Feb 2025 and 89271c23
# of 12 Jan 2026).  That build has no loop_full flag at all.
CHECKLIST_DEPLOYED = [item for item in CHECKLIST if item[0] not in ("checkLineExist", "checkNoLineIfVariant")]

NO_CLUE = -1  # Cell.qnum default (src/puzzle/Piece.js:20)
QUESTION = -2  # "?" clue


class DecodeError(Exception):
    pass


# ---------------------------------------------------------------------------
# Board model
# ---------------------------------------------------------------------------
class Board(object):
    """An instance plus an answer.

    water[r][c]  True for a water cell (engine: cell.ques === 6)
    qnum[r][c]   -1 no clue, -2 "?", otherwise the number (engine: cell.qnum)
    loop_full    variant flag "All cells must be visited"
    edges        set of frozenset({(r, c), (r2, c2)}): the borders between two
                 orthogonally adjacent cells that carry a line (border.line > 0)
    """

    def __init__(self, rows, cols):
        self.rows = rows
        self.cols = cols
        self.water = [[False] * cols for _ in range(rows)]
        self.qnum = [[NO_CLUE] * cols for _ in range(rows)]
        self.loop_full = False
        self.edges = set()
        self.notes = []

    def cells(self):
        for r in range(self.rows):
            for c in range(self.cols):
                yield (r, c)

    def all_inner_edges(self):
        out = []
        for r in range(self.rows):
            for c in range(self.cols):
                if c + 1 < self.cols:
                    out.append(frozenset(((r, c), (r, c + 1))))
                if r + 1 < self.rows:
                    out.append(frozenset(((r, c), (r + 1, c))))
        return out

    def neighbours_on_line(self, cell):
        r, c = cell
        out = []
        for d in ((r - 1, c), (r + 1, c), (r, c - 1), (r, c + 1)):
            if 0 <= d[0] < self.rows and 0 <= d[1] < self.cols:
                if frozenset((cell, d)) in self.edges:
                    out.append(d)
        return out

    def lcnt(self):
        """Engine's cell.lcnt: number of lines on the four borders of a cell."""
        cnt = dict((cell, 0) for cell in self.cells())
        for e in self.edges:
            for cell in e:
                cnt[cell] += 1
        return cnt

    def copy_with_edges(self, edges):
        b = Board(self.rows, self.cols)
        b.water = [row[:] for row in self.water]
        b.qnum = [row[:] for row in self.qnum]
        b.loop_full = self.loop_full
        b.edges = set(edges)
        return b


# ---------------------------------------------------------------------------
# pzprv3 file decoder for the icewalk family, restricted to pid "waterwalk"
# ---------------------------------------------------------------------------
_INT_RE = re.compile(r"^[+-]?[0-9]+$")


def _js_int(token, what):
    """The engine applies unary plus to the token.  Only decimal integers are
    supported here; anything else is outside the documented format."""
    if not _INT_RE.match(token):
        raise DecodeError("unsupported %s token %r" % (what, token))
    return int(token)


def decode_pzprv3(text):
    # parser.js:65-67: tabs/CR before newlines are dropped, "/" is a newline.
    text = re.sub(r"[\t\r]*\n", "\n", text).replace("/", "\n")
    lines = text.split("\n")
    # parser.js:491-508
    first = lines.pop(0)
    if first.startswith("v:"):
        first = lines.pop(0)
    if not first.startswith("pzprv3"):
        raise DecodeError("not a pzprv3 file")
    pid = lines.pop(0)
    if pid != "waterwalk":
        raise DecodeError("pid is %r, expected 'waterwalk'" % pid)
    # parser.js:573-578: rows first, then cols
    rows = _js_int(lines.pop(0), "row count")
    cols = _js_int(lines.pop(0), "column count")
    if rows <= 0 or cols <= 0:
        raise DecodeError("non-positive board size")
    # parser.js:588-608: body ends at an old trailing URL, "info:{" or history
    body = []
    for ln in lines:
        if re.match(r"^http://", ln) or re.search(r"info:\{", ln) or re.search(r"history:\{|__HISTORY__", ln):
            break
        body.append(ln)

    board = Board(rows, cols)
    pos = [0]

    def read_line():
        pos[0] += 1
        return body[pos[0] - 1] if pos[0] - 1 < len(body) else None

    def item_list(nlines):
        # FileData.js:199-214: split on single spaces, drop empty strings
        items = []
        for _ in range(nlines):
            ln = read_line()
            if not ln:
                continue
            items.extend(t for t in ln.split(" ") if t != "")
        return items

    # icewalk.js:696 + FileData.js:425-438: optional line that is exactly "f"
    if pos[0] < len(body) and body[pos[0]] == "f":
        board.loop_full = True
        read_line()

    # icewalk.js:697-714 + FileData.js:253-262: one token per cell, row-major
    items = item_list(rows)
    for i, tok in enumerate(items):
        if i >= rows * cols:
            break  # FileData.js:248-250
        r, c = divmod(i, cols)
        if tok in ("A", "B", "C"):
            # shared decoder: ques = 6 and qans = 1..3 (qans is used only by firewalk)
            board.water[r][c] = True
            board.notes.append("token %s at r%d c%d treated as water" % (tok, r, c))
        elif tok == "#":
            board.water[r][c] = True
        elif tok == "-":
            board.qnum[r][c] = QUESTION
        elif tok != ".":
            board.qnum[r][c] = _js_int(tok, "cell")

    # icewalk.js:715 -> variety-common/FileData.js:410-418 -> FileData.js:297-300
    # (hasborder === 2, pzprv3 file): first the borders at even bx, odd by
    # ((cols + 1) per row, rows lines; the first and last of each row lie on the
    # outer frame), then the borders at odd bx, even by (cols per row, rows + 1
    # lines; the first and last line lie on the outer frame).
    def border_value(tok):
        if tok == "-1":
            return 0  # auxiliary cross mark (qsub = 2), no line
        if tok == "0":
            return 0
        return _js_int(tok, "border")

    items = item_list(rows)
    for i, tok in enumerate(items):
        if i >= rows * (cols + 1):
            break
        r, k = divmod(i, cols + 1)  # border at bx = 2k, by = 2r + 1
        if border_value(tok) > 0:  # Border.isLine(): line > 0 (Piece.js:916-918)
            if k == 0 or k == cols:
                raise DecodeError("line on the outer frame (row %d, side %s)" % (r, "left" if k == 0 else "right"))
            board.edges.add(frozenset(((r, k - 1), (r, k))))
    items = item_list(rows + 1)
    for i, tok in enumerate(items):
        if i >= (rows + 1) * cols:
            break
        j, c = divmod(i, cols)  # border at bx = 2c + 1, by = 2j
        if border_value(tok) > 0:
            if j == 0 or j == rows:
                raise DecodeError("line on the outer frame (column %d, side %s)" % (c, "top" if j == 0 else "bottom"))
            board.edges.add(frozenset(((j - 1, c), (j, c))))
    return board


# ---------------------------------------------------------------------------
# puzz.link URL body decoder for this id (used only by --published / --extras)
#   ?waterwalk/[f/]<cols>/<rows>/<body>      (parser.js:265-320)
#   body = decodeIce() then decodeNumber16() (icewalk.js:683-687,
#          variety-common/Encode.js:245-298 and 833-859, 898-900)
# ---------------------------------------------------------------------------
def decode_url(qdata):
    parts = qdata.split("/")
    pflag = ""
    if parts and parts[0] and not _INT_RE.match(parts[0]):
        pflag = parts.pop(0)
    cols = int(parts.pop(0))
    rows = int(parts.pop(0))
    bstr = "/".join(parts)
    board = Board(rows, cols)
    board.loop_full = "f" in pflag
    n = rows * cols
    # genericDecodeBinary: 5 cells per base-32 digit, most significant bit first
    c = 0
    i = 0
    used = 0
    while i < len(bstr):
        num = int(bstr[i], 32)
        for w in (16, 8, 4, 2, 1):
            if c < n:
                if num & w:
                    board.water[c // cols][c % cols] = True
                c += 1
        used = i + 1
        if c >= n:
            break
        i += 1
    bstr = bstr[used:]
    # genericDecodeNumber16
    c = 0
    i = 0
    while i < len(bstr) and c < n:
        ca = bstr[i]
        val, adv = None, 0
        if ca in "0123456789abcdef":
            val, adv = int(ca, 16), 1
        elif ca == "-":
            val, adv = int(bstr[i + 1:i + 3], 16), 3
        elif ca == "+":
            val, adv = int(bstr[i + 1:i + 4], 16), 4
        elif ca == "=":
            val, adv = int(bstr[i + 1:i + 4], 16) + 4096, 4
        elif ca in "%@":
            val, adv = int(bstr[i + 1:i + 4], 16) + 8192, 4
        elif ca == "*":
            val, adv = int(bstr[i + 1:i + 5], 16) + 12240, 5
        elif ca == "$":
            val, adv = int(bstr[i + 1:i + 6], 16) + 77776, 6
        elif ca == ".":
            val, adv = QUESTION, 1
        if val is not None:
            board.qnum[c // cols][c % cols] = val
            i += adv
            c += 1
        elif "g" <= ca <= "z":
            c += int(ca, 36) - 15
            i += 1
        else:
            i += 1
    return board


# ---------------------------------------------------------------------------
# (a) The engine's checklist, check by check
# ---------------------------------------------------------------------------
def same_terrain_sections(board):
    """Components of the engine's room graph for this family
    (icewalk.js:662-681 on top of AreaManager.js:228-255 and GraphBase.js):
    node = every cell; edge = two orthogonally adjacent cells whose common
    border carries a line and which have the same terrain.
    Returns {cell: (tuple_of_cells, is_closed)} where is_closed means that
    every cell of the component has exactly two lines (icewalk.js:677-679)."""
    lc = board.lcnt()
    comp_of = {}
    for start in board.cells():
        if start in comp_of:
            continue
        comp = [start]
        seen = set(comp)
        stack = [start]
        while stack:
            cur = stack.pop()
            for nb in board.neighbours_on_line(cur):
                if nb in seen:
                    continue
                if board.water[nb[0]][nb[1]] != board.water[cur[0]][cur[1]]:
                    continue
                seen.add(nb)
                comp.append(nb)
                stack.append(nb)
        closed = all(lc[x] == 2 for x in comp)
        info = (tuple(comp), closed)
        for x in comp:
            comp_of[x] = info
    return comp_of


def line_component_count(board):
    """Number of components of the line graph (LineManager.js): node = cell
    with at least one line, edge = border with a line."""
    lc = board.lcnt()
    seen = set()
    count = 0
    for start in board.cells():
        if lc[start] == 0 or start in seen:
            continue
        count += 1
        stack = [start]
        seen.add(start)
        while stack:
            cur = stack.pop()
            for nb in board.neighbours_on_line(cur):
                if nb not in seen:
                    seen.add(nb)
                    stack.append(nb)
    return count


def engine_order_codes(board, checklist=None):
    """All failing checks, in the engine's checklist order.  The engine (with
    its default multierr = false) reports only the first one."""
    if checklist is None:
        checklist = CHECKLIST
    lc = board.lcnt()
    sections = same_terrain_sections(board)
    cells = list(board.cells())
    failing = []

    def check_walk_length(flag):  # icewalk.js:786-818
        for cell in cells:
            qnum = board.qnum[cell[0]][cell[1]]
            if flag == 2:
                if not board.water[cell[0]][cell[1]]:
                    continue
                qnum = 2
            if qnum <= 0:
                continue
            comp, closed = sections[cell]
            if flag < 0 and not closed:
                continue
            d = len(comp)
            if (d > qnum) if flag > 0 else (d < qnum):
                return True
        return False

    for name, code in checklist:
        if name == "checkLineExist":  # Answer.js:376-385
            bad = all(lc[x] == 0 for x in cells)
        elif name == "checkBranchLine":  # Answer.js:393-395, 410-420
            bad = any(lc[x] == 3 for x in cells)
        elif name == "checkCrossLine":  # Answer.js:390-392
            bad = any(lc[x] == 4 for x in cells)
        elif name == "checkWaterWalk":  # icewalk.js:782-784
            bad = check_walk_length(2)
        elif name == "checkLessWalk":  # icewalk.js:776-778
            bad = check_walk_length(-1)
        elif name == "checkOverWalk":  # icewalk.js:779-781
            bad = check_walk_length(1)
        elif name == "checkOneLoop":  # Answer.js:327-343
            bad = line_component_count(board) > 1
        elif name == "checkNoLineOnNum":  # icewalk.js:820-824
            bad = any(board.qnum[x[0]][x[1]] != NO_CLUE and lc[x] == 0 for x in cells)
        elif name == "checkNoLineIfVariant":  # Answer.js:402-409, 399-401
            bad = board.loop_full and any(lc[x] == 0 for x in cells)
        elif name == "checkDeadendLine":  # Answer.js:396-398
            bad = any(lc[x] == 1 for x in cells)
        else:
            raise AssertionError(name)
        if bad:
            failing.append(code)
    return failing


# ---------------------------------------------------------------------------
# (b) The declarative specification V1..V7 (waterwalk.md, section 3)
# ---------------------------------------------------------------------------
def spec_violations(board):
    """Returns the list of violated conditions among V1..V7 (empty = valid).
    Deliberately written differently from (a): it walks the loop and cuts it
    into maximal runs of equal terrain."""
    lc = board.lcnt()
    cells = list(board.cells())
    out = []
    if not board.edges:
        out.append("V1")
    if any(lc[x] not in (0, 2) for x in cells):
        out.append("V2")
        return out  # V3..V5 are only defined for degree-0/2 line sets
    on_loop = [x for x in cells if lc[x] == 2]
    seq = []
    if on_loop:
        start = on_loop[0]
        prev, cur = None, start
        while True:
            seq.append(cur)
            nbs = board.neighbours_on_line(cur)
            nxt = nbs[0] if nbs[0] != prev else nbs[1]
            prev, cur = cur, nxt
            if cur == start:
                break
        if len(seq) != len(on_loop):
            out.append("V3")
    if on_loop and "V3" not in out:
        terr = [board.water[x[0]][x[1]] for x in seq]
        n = len(seq)
        run_len = {}
        if all(t == terr[0] for t in terr):
            for x in seq:
                run_len[x] = n  # the whole loop is one section
        else:
            k = next(i for i in range(n) if terr[i] != terr[i - 1])
            order = seq[k:] + seq[:k]
            i = 0
            while i < n:
                j = i
                while j + 1 < n and board.water[order[j + 1][0]][order[j + 1][1]] == board.water[order[i][0]][order[i][1]]:
                    j += 1
                for x in order[i:j + 1]:
                    run_len[x] = j - i + 1
                i = j + 1
        if any(board.water[x[0]][x[1]] and run_len[x] > 2 for x in seq):
            out.append("V4")
        if any(board.qnum[x[0]][x[1]] > 0 and run_len[x] != board.qnum[x[0]][x[1]] for x in seq):
            out.append("V5")
    if any(board.qnum[x[0]][x[1]] != NO_CLUE and lc[x] != 2 for x in cells):
        out.append("V6")
    if board.loop_full and any(lc[x] != 2 for x in cells):
        out.append("V7")
    return out


def spec_valid(board):
    return not spec_violations(board)


# ---------------------------------------------------------------------------
# Fixture loading
# ---------------------------------------------------------------------------
def default_fixture_path():
    here = os.path.dirname(os.path.abspath(__file__))
    return os.path.normpath(os.path.join(here, "..", "..", "references", "pzprjs_excerpts", "test_script", "waterwalk.js"))


def parse_fixture_js(src):
    start = src.find("failcheck")
    if start < 0:
        raise ValueError("no failcheck array found")
    end = src.find("inputs", start)
    block = src[start:end if end > 0 else len(src)]
    pat = re.compile(r'\[\s*(null|"[^"]*")\s*,\s*"(pzprv3[^"]*)"\s*(?:,\s*\{[^{}]*\}\s*)?\]')
    out = []
    for m in pat.finditer(block):
        code = None if m.group(1) == "null" else m.group(1)[1:-1]
        out.append((code, m.group(2)))
    m = re.search(r'result\s*:\s*"(pzprv3[^"]*)"', src)
    return out, (m.group(1) if m else None)


def load_fixtures(argv_path):
    path = argv_path or default_fixture_path()
    if os.path.isfile(path):
        with open(path, "r", encoding="utf-8") as fh:
            fixtures, input_result = parse_fixture_js(fh.read())
        note = "read from %s" % path
        if fixtures != EMBEDDED_FIXTURES or input_result != EMBEDDED_INPUT_RESULT:
            note += " (WARNING: differs from the embedded copy; the file is used)"
        else:
            note += " (identical to the embedded copy)"
        return fixtures, input_result, note
    if argv_path:
        raise SystemExit("fixture file not found: %s" % argv_path)
    return EMBEDDED_FIXTURES, EMBEDDED_INPUT_RESULT, "embedded copy (fixture file not found at %s)" % path


def run_fixtures(argv_path):
    fixtures, input_result, note = load_fixtures(argv_path)
    agree = 0
    agree_deployed = 0
    for idx, (expected, text) in enumerate(fixtures):
        try:
            board = decode_pzprv3(text)
            failing = engine_order_codes(board)
            first = failing[0] if failing else None
            violated = spec_violations(board)
            ok = (first == expected) and ((not violated) == (expected is None))
            dep = engine_order_codes(board, CHECKLIST_DEPLOYED)
            dep_first = dep[0] if dep else None
            agree_deployed += 1 if dep_first == expected else 0
            detail = "first-failing-check=%s all-failing=[%s] spec=%s deployed-build-first=%s" % (
                first, ",".join(failing), "valid" if not violated else "invalid(" + ",".join(violated) + ")", dep_first)
        except DecodeError as exc:
            ok = False
            detail = "DECODE ERROR: %s" % exc
        agree += 1 if ok else 0
        print("fixture %02d: expected=%s %s -> %s" % (idx, expected, detail, "AGREE" if ok else "DISAGREE"))
    fmt = "not present"
    if input_result is not None:
        try:
            b = decode_pzprv3(input_result)
            good = (b.rows, b.cols) == (2, 2) and b.water == [[True, True], [False, False]] and not b.edges
            fmt = "ok" if good else "UNEXPECTED DECODE"
        except DecodeError as exc:
            fmt = "DECODE ERROR: %s" % exc
    print("SUMMARY: %d fixtures checked, %d agree, %d disagree (checklist of repo commit 028ca1e and conditions V1..V7); "
          "%d of %d also agree under the shorter checklist of the build deployed on puzz.link; "
          "format check on the 'inputs' board: %s; fixtures %s"
          % (len(fixtures), agree, len(fixtures) - agree, agree_deployed, len(fixtures), fmt, note))
    return 0 if agree == len(fixtures) and fmt in ("ok", "not present") else 1


# ---------------------------------------------------------------------------
# Solver for the specification (only for --published and --selftest)
# ---------------------------------------------------------------------------
def solve(board, limit=2, node_limit=None, order=(1, 0)):
    """Enumerates the answers that satisfy V1..V7, up to `limit` of them.
    Returns (list_of_edge_sets, exhausted) where exhausted is False if the
    search stopped at `limit` or at `node_limit` search nodes."""
    rows, cols = board.rows, board.cols
    n = rows * cols
    water = [board.water[r][c] for r in range(rows) for c in range(cols)]
    clue = [board.qnum[r][c] for r in range(rows) for c in range(cols)]
    must = [clue[i] != NO_CLUE or board.loop_full for i in range(n)]
    ends = []
    inc = [[] for _ in range(n)]
    for r in range(rows):
        for c in range(cols):
            a = r * cols + c
            if c + 1 < cols:
                inc[a].append(len(ends))
                inc[a + 1].append(len(ends))
                ends.append((a, a + 1))
            if r + 1 < rows:
                inc[a].append(len(ends))
                inc[a + cols].append(len(ends))
                ends.append((a, a + cols))
    m = len(ends)
    same = [water[a] == water[b] for a, b in ends]
    wet = [water[a] and water[b] for a, b in ends]
    solutions = []
    seen = set()
    nodes = [0]
    state = {"stop": False}

    def to_edges(st):
        out = set()
        for e in range(m):
            if st[e] == 1:
                a, b = ends[e]
                out.add(frozenset((divmod(a, cols), divmod(b, cols))))
        return out

    def record(st):
        cand = board.copy_with_edges(to_edges(st))
        if spec_valid(cand):
            key = frozenset(cand.edges)
            if key not in seen:
                seen.add(key)
                solutions.append(cand.edges)
                if len(solutions) >= limit:
                    state["stop"] = True

    def propagate(st):
        """Returns False on contradiction.  Mutates st."""
        while True:
            changed = False
            on = [0] * n
            unk = [0] * n
            for e in range(m):
                a, b = ends[e]
                if st[e] == 1:
                    on[a] += 1
                    on[b] += 1
                elif st[e] == -1:
                    unk[a] += 1
                    unk[b] += 1
            for v in range(n):
                if on[v] > 2:
                    return False
                if on[v] == 2:
                    val = 0 if unk[v] else None
                elif on[v] == 1:
                    if unk[v] == 0:
                        return False
                    val = 1 if unk[v] == 1 else None
                else:
                    if must[v]:
                        if unk[v] < 2:
                            return False
                        val = 1 if unk[v] == 2 else None
                    else:
                        val = 0 if unk[v] == 1 else None
                if val is not None:
                    for e in inc[v]:
                        if st[e] == -1:
                            st[e] = val
                            changed = True
                if changed:
                    break
                if water[v]:
                    # a water cell may have at most one line to another water cell
                    won = sum(1 for e in inc[v] if wet[e] and st[e] == 1)
                    if won > 1:
                        return False
                    if won == 1:
                        for e in inc[v]:
                            if wet[e] and st[e] == -1:
                                st[e] = 0
                                changed = True
                    if changed:
                        break
                    if on[v] >= 1 or must[v]:
                        # ... hence at least one of its two lines goes to a ground cell
                        dry_on = sum(1 for e in inc[v] if not wet[e] and st[e] == 1)
                        dry_unk = [e for e in inc[v] if not wet[e] and st[e] == -1]
                        if dry_on == 0:
                            if not dry_unk:
                                return False
                            if len(dry_unk) == 1:
                                st[dry_unk[0]] = 1
                                changed = True
                                break
            if changed:
                continue
            # sections: components of same-terrain lines
            comp = [-1] * n
            members = []
            for v in range(n):
                if comp[v] != -1:
                    continue
                cid = len(members)
                comp[v] = cid
                group = [v]
                stack = [v]
                while stack:
                    cur = stack.pop()
                    for e in inc[cur]:
                        if st[e] == 1 and same[e]:
                            a, b = ends[e]
                            other = b if a == cur else a
                            if comp[other] == -1:
                                comp[other] = cid
                                group.append(other)
                                stack.append(other)
                members.append(group)
            want = []
            for group in members:
                vals = set(clue[v] for v in group if clue[v] > 0)
                if len(vals) > 1:
                    return False
                want.append(vals.pop() if vals else 0)
            for cid, group in enumerate(members):
                if want[cid] == 0:
                    continue
                size = len(group)
                if size > want[cid]:
                    return False
                grow = []
                for v in group:
                    for e in inc[v]:
                        if st[e] == -1 and same[e]:
                            a, b = ends[e]
                            other = b if a == v else a
                            if comp[other] == cid:
                                continue  # would close a loop inside the section; left to the loop rule
                            grow.append((e, comp[other]))
                if size < want[cid] and not grow:
                    # cannot grow any more unless a closing edge inside the section exists
                    inside = any(st[e] == -1 and same[e] and comp[ends[e][0]] == cid and comp[ends[e][1]] == cid
                                 for v in group for e in inc[v])
                    if not inside:
                        return False
                for e, ocid in grow:
                    total = size + len(members[ocid])
                    if size == want[cid] or total > want[cid] or (want[ocid] and want[ocid] != want[cid]):
                        if st[e] == -1:
                            st[e] = 0
                            changed = True
            if changed:
                continue
            # single loop: an unknown edge joining the two ends of one path would close a loop
            path = [-1] * n
            pid = 0
            for v in range(n):
                if path[v] != -1 or on[v] == 0:
                    continue
                stack = [v]
                path[v] = pid
                while stack:
                    cur = stack.pop()
                    for e in inc[cur]:
                        if st[e] == 1:
                            a, b = ends[e]
                            other = b if a == cur else a
                            if path[other] == -1:
                                path[other] = pid
                                stack.append(other)
                pid += 1
            closed_loop = [True] * pid
            for v in range(n):
                if path[v] != -1 and on[v] != 2:
                    closed_loop[path[v]] = False
            if any(closed_loop):
                record([1 if x == 1 else 0 for x in st])
                return False
            for e in range(m):
                if st[e] != -1:
                    continue
                a, b = ends[e]
                if path[a] != -1 and path[a] == path[b]:
                    trial = [1 if (x == 1 or i == e) else 0 for i, x in enumerate(st)]
                    record(trial)
                    if state["stop"]:
                        return False
                    st[e] = 0
                    changed = True
            if not changed:
                return True

    def choose(st):
        on = [0] * n
        unk = [0] * n
        for e in range(m):
            a, b = ends[e]
            if st[e] == 1:
                on[a] += 1
                on[b] += 1
            elif st[e] == -1:
                unk[a] += 1
                unk[b] += 1
        best = None
        for v in range(n):
            if unk[v] == 0:
                continue
            if on[v] == 1:
                rank = (0, unk[v])
            elif must[v]:
                rank = (1, unk[v])
            else:
                rank = (2, unk[v])
            if best is None or rank < best[0]:
                best = (rank, v)
        if best is None:
            return None
        for e in inc[best[1]]:
            if st[e] == -1:
                return e
        return None

    def search(st):
        if state["stop"]:
            return
        nodes[0] += 1
        if node_limit is not None and nodes[0] > node_limit:
            state["stop"] = True
            state["node_limit_hit"] = True
            return
        if not propagate(st):
            return
        e = choose(st)
        if e is None:
            record(st)
            return
        for val in order:
            nxt = st[:]
            nxt[e] = val
            search(nxt)
            if state["stop"]:
                return

    sys.setrecursionlimit(max(10000, sys.getrecursionlimit()))
    search([-1] * m)
    return solutions, not state["stop"], nodes[0]


# ---------------------------------------------------------------------------
# --selftest
# ---------------------------------------------------------------------------
def _lcg(seed):
    x = seed & 0xFFFFFFFF
    while True:
        x = (1103515245 * x + 12345) & 0x7FFFFFFF
        yield x >> 8


def _random_board(rows, cols, rng, allow_odd):
    b = Board(rows, cols)
    for r in range(rows):
        for c in range(cols):
            v = next(rng) % 100
            b.water[r][c] = v < 40
            w = next(rng) % 100
            if w < 30 and (allow_odd or not b.water[r][c]):
                pick = next(rng) % 10
                if pick == 0:
                    b.qnum[r][c] = QUESTION
                elif pick == 1 and allow_odd:
                    b.qnum[r][c] = 0
                else:
                    b.qnum[r][c] = 1 + next(rng) % (rows * cols)
    b.loop_full = allow_odd and next(rng) % 5 == 0
    return b


def _planted_board(rows, cols, cycles, rng, allow_odd):
    """A random board that is guaranteed to have at least one solution: a random
    loop is chosen first, then a terrain on which that loop has no water run
    longer than 2, then clues that are true for that loop."""
    for _ in range(200):
        cyc = cycles[next(rng) % len(cycles)]
        b = Board(rows, cols)
        for r in range(rows):
            for c in range(cols):
                b.water[r][c] = next(rng) % 100 < 40
        b.edges = set(cyc)
        if "V4" in spec_violations(b):
            continue
        sections = same_terrain_sections(b)
        lc = b.lcnt()
        for cell in b.cells():
            if lc[cell] != 2:
                continue
            if b.water[cell[0]][cell[1]] and not allow_odd:
                continue
            roll = next(rng) % 100
            if roll < 8:
                b.qnum[cell[0]][cell[1]] = QUESTION
            elif roll < 40:
                b.qnum[cell[0]][cell[1]] = len(sections[cell][0])
        b.loop_full = allow_odd and len(cyc) == rows * cols and next(rng) % 2 == 0
        assert spec_valid(b)
        return b.copy_with_edges([])
    return _random_board(rows, cols, rng, allow_odd)


def all_simple_cycles(rows, cols):
    """Every simple cycle of the rows x cols grid graph as a frozenset of edges
    (depth-first search from the smallest cell of the cycle; each cycle once)."""
    out = set()

    def nbrs(cell):
        r, c = cell
        for d in ((r - 1, c), (r + 1, c), (r, c - 1), (r, c + 1)):
            if 0 <= d[0] < rows and 0 <= d[1] < cols:
                yield d

    for start in ((r, c) for r in range(rows) for c in range(cols)):
        path = [start]
        used = set(path)

        def extend():
            cur = path[-1]
            for nb in nbrs(cur):
                if nb == start and len(path) >= 4:
                    out.add(frozenset(frozenset((path[i], path[(i + 1) % len(path)])) for i in range(len(path))))
                elif nb > start and nb not in used:
                    path.append(nb)
                    used.add(nb)
                    extend()
                    used.discard(nb)
                    path.pop()

        extend()
    return out


def run_selftest():
    rng = _lcg(20261118)
    total = 0
    accepted = 0
    mismatches = 0
    for rows, cols, nboards in ((2, 2, 40), (2, 3, 40), (3, 3, 40), (2, 4, 10), (3, 4, 2)):
        cycles = sorted(all_simple_cycles(rows, cols), key=lambda cy: sorted(tuple(sorted(e)) for e in cy))
        for k in range(nboards):
            if k % 4 < 2:
                base = _random_board(rows, cols, rng, allow_odd=(k % 2 == 1))
            else:
                base = _planted_board(rows, cols, cycles, rng, allow_odd=(k % 2 == 1))
            all_edges = base.all_inner_edges()
            for mask in range(1 << len(all_edges)):
                b = base.copy_with_edges(e for i, e in enumerate(all_edges) if mask >> i & 1)
                a_ok = not engine_order_codes(b)
                s_ok = spec_valid(b)
                total += 1
                accepted += 1 if a_ok else 0
                if a_ok != s_ok:
                    mismatches += 1
    print("selftest 1: checklist emulation vs declarative V1..V7 on %d (board, answer) pairs: %d accepted by both, %d mismatches"
          % (total, accepted, mismatches))

    # solver vs brute force over ALL subsets of edges (small boards)
    rng = _lcg(424242)
    boards = 0
    bad = 0
    with_solutions = 0
    nsol = 0
    for rows, cols, nboards in ((3, 3, 100), (3, 4, 6)):
        cycles = sorted(all_simple_cycles(rows, cols), key=lambda cy: sorted(tuple(sorted(e)) for e in cy))
        for k in range(nboards):
            if k % 2 == 0:
                base = _random_board(rows, cols, rng, allow_odd=(k % 3 == 2))
            else:
                base = _planted_board(rows, cols, cycles, rng, allow_odd=(k % 3 == 2))
            all_edges = base.all_inner_edges()
            brute = set()
            for mask in range(1 << len(all_edges)):
                edges = frozenset(e for i, e in enumerate(all_edges) if mask >> i & 1)
                if spec_valid(base.copy_with_edges(edges)):
                    brute.add(edges)
            via_cycles = set(cy for cy in cycles if spec_valid(base.copy_with_edges(cy)))
            found, exhausted, _ = solve(base, limit=10 ** 9)
            boards += 1
            with_solutions += 1 if brute else 0
            nsol += len(brute)
            if not exhausted or set(frozenset(s) for s in found) != brute or via_cycles != brute:
                bad += 1
    print("selftest 2: solver vs all-subsets brute force vs cycle enumeration on %d random boards (%d solvable, %d solutions in total): %d mismatches"
          % (boards, with_solutions, nsol, bad))

    # solver vs enumeration of all simple cycles (larger boards)
    boards2 = 0
    bad2 = 0
    with_solutions2 = 0
    nsol2 = 0
    for rows, cols, nboards in ((4, 4, 60), (4, 5, 30), (5, 5, 12)):
        cycles = sorted(all_simple_cycles(rows, cols), key=lambda cy: sorted(tuple(sorted(e)) for e in cy))
        for k in range(nboards):
            if k % 4 == 0:
                base = _random_board(rows, cols, rng, allow_odd=(k % 3 == 2))
            else:
                base = _planted_board(rows, cols, cycles, rng, allow_odd=(k % 3 == 2))
            brute = set(cy for cy in cycles if spec_valid(base.copy_with_edges(cy)))
            found, exhausted, _ = solve(base, limit=10 ** 9)
            boards2 += 1
            with_solutions2 += 1 if brute else 0
            nsol2 += len(brute)
            if not exhausted or set(frozenset(s) for s in found) != brute:
                bad2 += 1
    print("selftest 3: solver vs enumeration of all simple cycles on %d random boards up to 5x5 (%d solvable, %d solutions in total): %d mismatches"
          % (boards2, with_solutions2, nsol2, bad2))
    return 0 if mismatches == 0 and bad == 0 and bad2 == 0 else 1


# ---------------------------------------------------------------------------
# --extras
# ---------------------------------------------------------------------------
def _board_from_rows(rows_txt, edges, loop_full=False):
    """rows_txt: list of strings of tokens ('.', '#', '-', number, or '#N' for a
    numbered water cell); edges: list of ((r, c), (r2, c2))."""
    grid = [row.split() for row in rows_txt]
    b = Board(len(grid), len(grid[0]))
    for r, row in enumerate(grid):
        for c, tok in enumerate(row):
            if tok.startswith("#"):
                b.water[r][c] = True
                tok = tok[1:] or "."
            if tok == "-":
                b.qnum[r][c] = QUESTION
            elif tok != ".":
                b.qnum[r][c] = int(tok)
    b.loop_full = loop_full
    for a, d in edges:
        assert abs(a[0] - d[0]) + abs(a[1] - d[1]) == 1
        b.edges.add(frozenset((a, d)))
    return b


def _cycle(cells):
    return [(cells[i], cells[(i + 1) % len(cells)]) for i in range(len(cells))]


def _path(cells):
    return [(cells[i], cells[i + 1]) for i in range(len(cells) - 1)]


SQ = [(0, 0), (0, 1), (1, 1), (1, 0)]  # the 4-cell loop in the top-left corner
RECT6 = [(0, 0), (0, 1), (0, 2), (1, 2), (1, 1), (1, 0)]  # 2x3 loop


def run_extras():
    demos = [
        ("empty answer, no clues", _board_from_rows([". .", ". ."], []), "brNoLine"),
        ("empty answer, loop_full", _board_from_rows([". .", ". ."], [], True), "brNoLine"),
        ("all-ground loop, clue 4 = loop length", _board_from_rows(["4 .", ". ."], _cycle(SQ)), None),
        ("all-ground loop, clue 3 < loop length 4", _board_from_rows(["3 .", ". ."], _cycle(SQ)), "bkSizeGt"),
        ("all-ground loop, clue 5 > loop length 4", _board_from_rows(["5 .", ". ."], _cycle(SQ)), "bkSizeLt"),
        ("all-water loop of 4 cells", _board_from_rows(["# #", "# #"], _cycle(SQ)), "bkSizeGt2"),
        ("loop with water run of 2 (turning on water) and ground run of 2", _board_from_rows(["# #", "2 ."], _cycle(SQ)), None),
        ("'?' clue off the loop", _board_from_rows([". . -", ". . ."], _cycle(SQ)), "lnIsolate"),
        ("'?' clue on the loop", _board_from_rows(["- . .", ". . ."], _cycle(SQ)), None),
        ("clue 0 (file/URL only) off the loop", _board_from_rows([". . 0", ". . ."], _cycle(SQ)), "lnIsolate"),
        ("clue 0 (file/URL only) on the loop", _board_from_rows(["0 . .", ". . ."], _cycle(SQ)), None),
        ("unnumbered ground cell off the loop, loop_full off", _board_from_rows([". . .", ". . ."], _cycle(SQ)), None),
        ("unvisited cells, loop_full on", _board_from_rows([". . .", ". . ."], _cycle(SQ), True), "ceNoLine"),
        ("all cells visited, loop_full on, water cells included", _board_from_rows([". # .", ". # ."], _cycle(RECT6), True), None),
        ("numbered water cell (URL only): number counts the water run (2)", _board_from_rows(["#2 #", ". ."], _cycle(SQ)), None),
        ("numbered water cell (URL only) with 1 on a water run of 2", _board_from_rows(["#1 #", ". ."], _cycle(SQ)), "bkSizeGt"),
        ("two different clues in one ground section", _board_from_rows(["2 3", "# #"], _cycle(SQ)), "bkSizeLt"),
        ("open path of 3 water cells (dead ends)", _board_from_rows(["# # #", ". . ."], _path([(0, 0), (0, 1), (0, 2)])), "bkSizeGt2"),
        ("clue section too short but not closed: reported as dead end", _board_from_rows(["5 . .", ". . ."], _path([(0, 0), (0, 1), (0, 2)])), "lnDeadEnd"),
        ("adjacent water cells not joined by a line do not form a run",
         _board_from_rows([". # .", ". # .", ". . ."], _cycle([(0, 0), (0, 1), (0, 2), (1, 2), (2, 2), (2, 1), (1, 1), (1, 0)])), None),
    ]
    bad = 0
    for label, board, want in demos:
        failing = engine_order_codes(board)
        first = failing[0] if failing else None
        violated = spec_violations(board)
        ok = first == want and (not violated) == (want is None)
        bad += 0 if ok else 1
        if board.loop_full:
            dep_txt = "n/a (no loop_full)"
        else:
            dep = engine_order_codes(board, CHECKLIST_DEPLOYED)
            dep_txt = str(dep[0] if dep else None)
        print("demo: %-72s first-failing-check=%-10s spec=%-16s deployed-build-first=%s%s" % (
            label, first, "valid" if not violated else "invalid(" + ",".join(violated) + ")", dep_txt, "" if ok else "  <-- UNEXPECTED"))
    # Example of arXiv:2510.21938v2, figure "A Water Walk instance (left) and one of
    # its solutions (right)", transcribed from the TikZ code in main.tex lines 680-758
    # (TikZ y grows upwards; here row 0 is the top row).
    paper_rows = ["# # # # #",
                  ". # . . #",
                  ". # # 1 #",
                  "2 . . 3 #",
                  "# # . # #"]
    xy = [(0.5, 0.5), (2.5, 0.5), (2.5, 1.5), (4.5, 1.5), (4.5, 2.5), (2.5, 2.5), (2.5, 3.5), (1.5, 3.5), (1.5, 2.5), (0.5, 2.5)]
    corners = [(4 - int(y), int(x)) for x, y in xy]
    edges = []
    for i in range(len(corners)):
        a, d = corners[i], corners[(i + 1) % len(corners)]
        step = ((d[0] > a[0]) - (d[0] < a[0]), (d[1] > a[1]) - (d[1] < a[1]))
        cur = a
        while cur != d:
            nxt = (cur[0] + step[0], cur[1] + step[1])
            edges.append((cur, nxt))
            cur = nxt
    paper = _board_from_rows(paper_rows, edges)
    failing = engine_order_codes(paper)
    violated = spec_violations(paper)
    print("paper example (arXiv:2510.21938v2 Water Walk figure): first-failing-check=%s spec=%s"
          % (failing[0] if failing else None, "valid" if not violated else "invalid(" + ",".join(violated) + ")"))
    sols, exhausted, _ = solve(paper.copy_with_edges([]), limit=1000)
    print("paper example instance: %d solution(s) under this specification (search exhausted: %s); the published one is %s"
          % (len(sols), exhausted, "among them" if paper.edges in sols else "NOT among them"))
    return 0 if bad == 0 and not failing and not violated else 1


# ---------------------------------------------------------------------------
# --published
# ---------------------------------------------------------------------------
PUBLISHED = [
    ("engine sample puzzle (test/script/waterwalk.js, url field)", "5/5/660cc5i6s3k6"),
    ("inventor, brokensign.com post #105 (8 June 2023)", "9/9/66cfg6s1o3m0v3660g2i5o3k1g2p4q3p6g1k6o4i3g"),
    ("inventor, brokensign.com post #116 (24 August 2023)", "10/10/0c3cr0o61mdgc30r6o605i2j6h4r3h6j6h5k6l36l2k6h3j6h2r3h6j3i4"),
]


def render(board, edges=None):
    out = []
    for r in range(board.rows):
        row = []
        for c in range(board.cols):
            q = board.qnum[r][c]
            tok = "." if q == NO_CLUE else ("?" if q == QUESTION else str(q))
            row.append(("#" if board.water[r][c] else "") + (tok if not (board.water[r][c] and tok == ".") else ""))
        out.append(" ".join("%-3s" % t for t in row).rstrip())
    return "\n".join(out)


def run_published():
    status = 0
    for label, qdata in PUBLISHED:
        board = decode_url(qdata)
        sols, exhausted, nodes = solve(board, limit=2)
        print("%s: %dx%d (cols x rows), %d water cells, %d clue cells -> %d solution(s) found, search exhausted: %s, %d search nodes"
              % (label, board.cols, board.rows, sum(sum(1 for w in row if w) for row in board.water),
                 sum(sum(1 for q in row if q != NO_CLUE) for row in board.qnum), len(sols), exhausted, nodes))
        print(render(board))
        if len(sols) != 1 or not exhausted:
            status = 1
        if qdata == PUBLISHED[0][1] and sols:
            accepted = decode_pzprv3(EMBEDDED_FIXTURES[-1][1])
            print("  the engine's accepted fixture answer %s this solution" % ("equals" if accepted.edges == sols[0] else "DIFFERS FROM"))
    return status


def main(argv):
    args = argv[1:]
    if "--selftest" in args:
        return run_selftest()
    if "--extras" in args:
        return run_extras()
    if "--published" in args:
        return run_published()
    path = args[0] if args else None
    return run_fixtures(path)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
