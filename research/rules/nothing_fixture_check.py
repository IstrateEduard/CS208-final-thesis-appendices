#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
All or Nothing (puzz.link id "nothing") -- fixture check for the rules specification
in research/rules/nothing.md.

What this script is
-------------------
* A decoder for the engine's "pzprv3" text format, worked out from the engine's FileIO
  code (pzprjs commit 028ca1e: src/variety/country.js FileIO.decodeData,
  src/variety-common/FileData.js, src/puzzle/FileData.js, src/pzpr/parser.js).
* A validator that implements the specification (rules V1..V7 of nothing.md) and nothing
  else.  It does NOT execute any pzprjs code.
* A check of that validator against the engine's own test boards
  (test/script/nothing.js, copied to references/pzprjs_excerpts/test_script/nothing.js).

Run:   python3 -I nothing_fixture_check.py            (fixtures + extra checks + summary)
       python3 -I nothing_fixture_check.py -v         (also draw every board)
       python3 -I nothing_fixture_check.py --edge-cases   (what the specification says
                                                           about the edge cases of section 4)
       python3 -I nothing_fixture_check.py --self-test    (re-run the three internal checks
                                                           quoted in sections 3.4, 3.5 and 8)
       python3 -I nothing_fixture_check.py FILE.js    (use another copy of the fixture file)

Output: one line per fixture, then the extra checks, then one SUMMARY line.
Standard library only.  Exit status 0 = every fixture agrees and every check passes.

Coordinates used here: cell (r, c), r = row from the top (0-based), c = column from the
left.  vq[r][c] / vl[r][c] belong to the edge between cells (r, c) and (r, c+1);
hq[r][c] / hl[r][c] belong to the edge between cells (r, c) and (r+1, c).
"""

import os
import re
import sys

# ---------------------------------------------------------------------------
# 0. Embedded verbatim copy of the engine fixtures (pzprjs 028ca1e, test/script/nothing.js)
#    Used when the fixture file is not found; compared with the file when it is found.
# ---------------------------------------------------------------------------
EMBEDDED_URL = '5/5/jtbl6r52'
EMBEDDED_FAILCHECK = [
    ('lnBranch',
     'pzprv3.2/nothing/5/5/1 0 0 1 /1 1 1 1 /0 1 0 1 /0 1 1 1 /0 1 0 1 /0 0 1 1 0 /1 1 0 1 1 /'
     '0 0 1 0 1 /0 0 0 1 0 /. . . . . /. . . . . /. . . . . /. . . . . /. . . . . /0 0 0 0 /'
     '0 0 0 0 /0 0 0 0 /1 0 0 0 /0 0 0 0 /0 0 0 0 0 /0 0 0 0 0 /1 0 0 0 0 /1 0 0 0 0 /'
     '0 0 0 0 0 /0 0 0 0 0 /0 0 0 0 0 /0 0 0 0 0 /0 0 0 0 0 /'
     ),
    ('lnCross',
     'pzprv3.2/nothing/5/5/1 0 0 1 /1 1 1 1 /0 1 0 1 /0 1 1 1 /0 1 0 1 /0 0 1 1 0 /1 1 0 1 1 /'
     '0 0 1 0 1 /0 0 0 1 0 /. . . . . /. . . . . /. . . . . /. . . . . /. . . . . /0 0 0 0 /'
     '0 0 0 0 /0 0 0 0 /1 1 0 0 /0 0 0 0 /0 0 0 0 0 /0 0 0 0 0 /0 1 0 0 0 /0 1 0 0 0 /'
     '0 0 0 0 0 /0 0 0 0 0 /0 0 0 0 0 /0 0 0 0 0 /0 0 0 0 0 /'
     ),
    ('bkLineNe',
     'pzprv3.2/nothing/5/5/1 0 0 1 /1 1 1 1 /0 1 0 1 /0 1 1 1 /0 1 0 1 /0 0 1 1 0 /1 1 0 1 1 /'
     '0 0 1 0 1 /0 0 0 1 0 /. . . . . /. . . . . /. . . . . /. . . . . /. . . . . /0 1 1 1 /'
     '0 1 0 0 /1 1 0 0 /0 1 0 0 /1 0 1 1 /0 1 0 0 1 /0 0 1 0 1 /1 0 0 0 1 /1 1 1 0 1 /'
     '1 0 0 0 0 /1 0 0 1 0 /0 0 0 0 0 /0 0 0 0 0 /0 0 0 0 0 /'
     ),
    ('lnPlLoop',
     'pzprv3.2/nothing/5/5/1 0 0 1 /1 1 1 1 /0 1 0 1 /0 1 1 1 /0 1 0 1 /0 0 1 1 0 /1 1 0 1 1 /'
     '0 0 1 0 1 /0 0 0 1 0 /. . . . . /. . . . . /. . . . . /. . . . . /. . . . . /0 1 1 1 /'
     '0 1 0 0 /1 0 1 0 /0 0 1 0 /1 0 1 1 /0 1 0 0 1 /0 0 1 0 1 /1 1 0 1 1 /1 1 1 0 1 /'
     '1 0 0 0 0 /1 0 0 1 0 /0 0 0 0 0 /0 0 0 0 0 /0 0 0 0 0 /'
     ),
    ('bkPassTwice',
     'pzprv3.2/nothing/5/5/1 0 0 1 /1 1 1 1 /0 1 0 1 /0 1 1 1 /0 1 0 1 /0 0 1 1 0 /1 1 0 1 1 /'
     '0 0 1 0 1 /0 0 0 1 0 /. . . . . /. . . . . /. . . . . /. . . . . /. . . . . /1 1 1 1 /'
     '0 1 0 0 /0 0 1 0 /0 0 1 0 /1 0 1 1 /1 0 0 0 1 /1 1 1 0 1 /1 1 0 1 1 /1 1 1 0 1 /'
     '0 0 0 0 0 /0 0 0 1 0 /0 0 0 0 0 /0 0 0 0 0 /0 0 0 0 0 /'
     ),
    ('cbNoLine',
     'pzprv3.2/nothing/5/5/1 0 0 1 /1 1 1 1 /0 1 0 1 /0 1 1 1 /0 1 0 1 /0 0 1 1 0 /1 1 0 1 1 /'
     '0 0 1 0 1 /0 0 0 1 0 /. . . . . /. . . . . /. . . . . /. . . . . /. . . . . /0 1 1 1 /'
     '0 0 0 0 /1 0 0 0 /0 1 0 0 /1 0 1 1 /0 1 0 0 1 /0 1 0 0 1 /1 0 0 0 1 /1 1 1 0 1 /'
     '0 0 0 0 0 /0 0 0 0 0 /0 0 0 0 0 /0 0 0 0 0 /0 0 0 0 0 /'
     ),
    ('lnDeadEnd',
     'pzprv3.2/nothing/5/5/1 0 0 1 /1 1 1 1 /0 1 0 1 /0 1 1 1 /0 1 0 1 /0 0 1 1 0 /1 1 0 1 1 /'
     '0 0 1 0 1 /0 0 0 1 0 /. . . . . /. . . . . /. . . . . /. . . . . /. . . . . /0 1 1 1 /'
     '0 0 0 1 /1 0 0 0 /0 1 0 1 /1 0 1 1 /0 1 0 0 1 /0 1 0 0 0 /1 0 0 1 0 /1 1 1 0 1 /'
     '1 0 0 0 0 /1 0 0 0 0 /0 0 0 0 1 /0 0 0 0 0 /0 0 0 0 0 /'
     ),
    (None,
     'pzprv3.2/nothing/5/5/1 0 0 1 /1 1 1 1 /0 1 0 1 /0 1 1 1 /0 1 0 1 /0 0 1 1 0 /1 1 0 1 1 /'
     '0 0 1 0 1 /0 0 0 1 0 /. . . . . /. . . . . /. . . . . /. . . . . /. . . . . /0 1 1 1 /'
     '0 0 1 1 /1 0 1 0 /0 1 0 1 /1 0 1 1 /0 1 0 0 1 /0 1 1 0 0 /1 0 0 1 0 /1 1 1 0 1 /'
     '1 2 2 2 2 /1 2 2 2 2 /2 2 2 2 1 /2 2 2 2 2 /2 2 2 2 2 /'
     ),
]
EMBEDDED_INPUT_RESULT = (
    'pzprv3.2/nothing/3/3/1 1 /1 1 /1 1 /0 0 0 /0 0 0 /. . . /. . . /. . . /0 0 /0 0 /0 0 /'
    '0 0 0 /0 0 0 /1 2 2 /1 2 2 /1 2 2 /'
)

# The inventor's worked example (Naoki Inaba, http://inabapuzzle.com/honkaku/nothing.pdf,
# box "例題"): 4x4 board.  TRANSCRIBED BY HAND from the picture in that PDF: one letter per
# region, and the loop of the printed answer as a closed walk over cells (r, c).
INABA_EXAMPLE_REGIONS = ["AAAB",
                         "CDEE",
                         "FDGH",
                         "FFGG"]
INABA_EXAMPLE_LOOP = [(0, 0), (0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 3), (3, 2),
                      (2, 2), (2, 1), (1, 1), (1, 0)]

# The worked example of the source paper (arXiv:2510.21938v2, Figure "An All or Nothing
# instance (left) and one of its solutions (right)"): TikZ coordinates copied from main.tex
# (macro \drawcommonboundaries and the \draw[pathstyle] path).  x to the right, y upwards,
# 5x5 cells.  Re-read from main.tex and compared when that file is available.
PAPER_EXAMPLE_SIZE = (5, 5)  # (width, height) in cells
PAPER_EXAMPLE_BOUNDARIES = [((0, 2), (5, 2)), ((1, 3), (3, 3)), ((1, 3), (1, 5)),
                            ((2, 2), (2, 3)), ((3, 2), (3, 3)), ((4, 3), (5, 3)),
                            ((4, 3), (4, 5)), ((2, 1), (2, 2)), ((3, 0), (3, 1)),
                            ((2, 1), (3, 1))]
PAPER_EXAMPLE_PATH = [(2.5, 2.5), (0.5, 2.5), (0.5, 4.5), (1.5, 4.5), (1.5, 3.5), (2.5, 3.5),
                      (2.5, 4.5), (3.5, 4.5), (3.5, 2.5), (4.5, 2.5), (4.5, 0.5), (3.5, 0.5),
                      (3.5, 1.5), (2.5, 1.5), (2.5, 2.5)]


# ---------------------------------------------------------------------------
# 1. Board model
# ---------------------------------------------------------------------------
class Board(object):
    """A puzzle instance plus an answer.

    Instance : rows, cols, vq, hq   (1 = region border on that edge, 0 = none)
    Answer   : vl, hl               (line value on that edge; the engine writes 0 or 1)
    Ignored by every check (kept only so that files round-trip):
               qnum (cell numbers: unused in this genre), qsub (cell colour marks),
               vx, hx (cross marks on edges)
    """

    def __init__(self, rows, cols):
        self.rows, self.cols = rows, cols
        self.vq = [[0] * (cols - 1) for _ in range(rows)]
        self.hq = [[0] * cols for _ in range(rows - 1)]
        self.vl = [[0] * (cols - 1) for _ in range(rows)]
        self.hl = [[0] * cols for _ in range(rows - 1)]
        self.vx = [[False] * (cols - 1) for _ in range(rows)]
        self.hx = [[False] * cols for _ in range(rows - 1)]
        self.qnum = [[-1] * cols for _ in range(rows)]
        self.qsub = [[0] * cols for _ in range(rows)]

    # edge between two orthogonally adjacent cells -> ('v'|'h', r, c)
    @staticmethod
    def edge_between(a, b):
        (r1, c1), (r2, c2) = sorted([a, b])
        if r1 == r2 and c2 == c1 + 1:
            return ('v', r1, c1)
        if c1 == c2 and r2 == r1 + 1:
            return ('h', r1, c1)
        raise ValueError("cells %r and %r are not orthogonally adjacent" % (a, b))

    def set_line(self, a, b, value=1):
        kind, r, c = self.edge_between(a, b)
        (self.vl if kind == 'v' else self.hl)[r][c] = value

    def set_border(self, a, b, value=1):
        kind, r, c = self.edge_between(a, b)
        (self.vq if kind == 'v' else self.hq)[r][c] = value

    def clear_lines(self):
        self.vl = [[0] * (self.cols - 1) for _ in range(self.rows)]
        self.hl = [[0] * self.cols for _ in range(self.rows - 1)]

    def line_edges(self):
        """The answer as a set of edges (the solution object of the specification)."""
        s = set()
        for r in range(self.rows):
            for c in range(self.cols - 1):
                if self.vl[r][c] > 0:
                    s.add(('v', r, c))
        for r in range(self.rows - 1):
            for c in range(self.cols):
                if self.hl[r][c] > 0:
                    s.add(('h', r, c))
        return frozenset(s)


# ---------------------------------------------------------------------------
# 2. Decoder / encoder for the pzprv3 file format of "nothing"
#    (parser.js parseFile/parseFileType/parseFileData; country.js FileIO.decodeData;
#     puzzle/FileData.js decodeObj/decodeCell/decodeBorder/getItemList;
#     variety-common/FileData.js decodeBorderQues/decodeCellQnum/decodeBorderLine/decodeCellQsub)
# ---------------------------------------------------------------------------
class _Lines(object):
    """FileIO.readLine / getItemList: a line cursor; items are the space-separated
    tokens of the next n lines, flattened (empty tokens dropped)."""

    def __init__(self, lines):
        self.lines, self.pos = lines, 0

    def read_line(self):
        self.pos += 1
        return self.lines[self.pos - 1] if self.pos - 1 < len(self.lines) else None

    def item_list(self, n):
        items = []
        for _ in range(n):
            line = self.read_line()
            if not line:
                continue
            items.extend(tok for tok in line.split(' ') if tok != '')
        return items


def _walk(startbx, startby, endbx, endby, items):
    """FileIO.decodeObj: pair the items with board coordinates (bx, by), stepping by 2,
    row by row.  Cells sit at (odd, odd); edges between horizontal neighbours at
    (even, odd); edges between vertical neighbours at (odd, even)."""
    bx, by = startbx, startby
    for tok in items:
        yield bx, by, tok
        bx += 2
        if bx > endbx:
            bx, by = startbx, by + 2
        if by > endby:
            break


def decode_pzprv3(text):
    """Return (Board, info) for a pzprv3 string of genre "nothing"."""
    # parser.js parseFile: '/' and newline are the same separator
    lines = re.sub(r'[\t\r]*\n', '\n', text).replace('/', '\n').split('\n')
    first = lines.pop(0)
    variant = None
    if first.startswith('v:'):
        variant, first = first[2:], lines.pop(0)
    if not first.startswith('pzprv3'):
        raise ValueError("not a pzprv3 file: %r" % first)
    m = re.search(r'pzprv3\.(\d+)', first)
    filever = int(m.group(1)) if m else 0
    pid = lines.pop(0)
    if pid != 'nothing':
        raise ValueError("genre is %r, expected 'nothing'" % pid)
    rows = int(lines.pop(0))          # the file gives ROWS first, then COLS
    cols = int(lines.pop(0))
    if rows <= 0 or cols <= 0:
        raise ValueError("bad size")
    b = Board(rows, cols)
    cur = _Lines(lines)

    def borders(setter):
        # FileIO.decodeBorder with board.hasborder == 1 (inner edges only):
        # first the edges between horizontal neighbours ("vertical" border segments),
        # rows lines of cols-1 items; then the edges between vertical neighbours,
        # rows-1 lines of cols items.
        for bx, by, tok in _walk(2, 1, 2 * cols - 2, 2 * rows - 1, cur.item_list(rows)):
            r, c = by >> 1, (bx >> 1) - 1
            if 0 <= r < rows and 0 <= c < cols - 1:
                setter('v', r, c, tok)
        for bx, by, tok in _walk(1, 2, 2 * cols - 1, 2 * rows - 2, cur.item_list(rows - 1)):
            r, c = (by >> 1) - 1, bx >> 1
            if 0 <= r < rows - 1 and 0 <= c < cols:
                setter('h', r, c, tok)

    def cells(setter):
        for bx, by, tok in _walk(1, 1, 2 * cols - 1, 2 * rows - 1, cur.item_list(rows)):
            r, c = by >> 1, bx >> 1
            if 0 <= r < rows and 0 <= c < cols:
                setter(r, c, tok)

    # (1) region borders.  filever >= 2: decodeBorderQues; older: decodeAreaRoom.
    if filever >= 2:
        def set_ques(kind, r, c, tok):
            if tok == '1':
                (b.vq if kind == 'v' else b.hq)[r][c] = 1
        borders(set_ques)
    else:
        # decodeAreaRoom (not exercised by any fixture): a line with the room count,
        # then a rows x cols grid of room ids; border = the two ids differ.
        cur.read_line()
        ids = cur.item_list(rows)
        for r in range(rows):
            for c in range(cols):
                here = ids[r * cols + c]
                if c + 1 < cols and ids[r * cols + c + 1] != here:
                    b.vq[r][c] = 1
                if r + 1 < rows and ids[(r + 1) * cols + c] != here:
                    b.hq[r][c] = 1

    # (2) cell numbers (decodeCellQnum): '.' = none, '-' = '?', else the number.
    def set_qnum(r, c, tok):
        if tok == '-':
            b.qnum[r][c] = -2
        elif tok != '.':
            b.qnum[r][c] = int(tok)
    cells(set_qnum)

    # (3) lines (decodeBorderLine): '-1' = cross mark, '0' = nothing, else line value.
    def set_line(kind, r, c, tok):
        if tok == '-1':
            (b.vx if kind == 'v' else b.hx)[r][c] = True
        elif tok != '0':
            (b.vl if kind == 'v' else b.hl)[r][c] = int(tok)
    borders(set_line)

    # (4) cell marks (decodeCellQsub): '0' = none, else the mark value.
    def set_qsub(r, c, tok):
        if tok != '0':
            b.qsub[r][c] = int(tok)
    cells(set_qsub)

    rest = [ln for ln in lines[cur.pos:] if ln != '']
    return b, {'filever': filever, 'variant': variant, 'rest': rest}


def encode_pzprv3(b):
    """Mirror of country.js FileIO.encodeData + parser.js output, with '/' as the line
    separator (the notation of the engine's test files)."""
    out = ['pzprv3.2', 'nothing', str(b.rows), str(b.cols)]

    def row(tokens):
        out.append(''.join(t + ' ' for t in tokens))

    for r in range(b.rows):
        row('1' if v == 1 else '0' for v in b.vq[r])
    for r in range(b.rows - 1):
        row('1' if v == 1 else '0' for v in b.hq[r])
    for r in range(b.rows):
        row(str(n) if n >= 0 else ('-' if n == -2 else '.') for n in b.qnum[r])

    def line_tok(v, x):
        return str(v) if v > 0 else ('-1' if x else '0')

    for r in range(b.rows):
        row(line_tok(v, x) for v, x in zip(b.vl[r], b.vx[r]))
    for r in range(b.rows - 1):
        row(line_tok(v, x) for v, x in zip(b.hl[r], b.hx[r]))
    for r in range(b.rows):
        row(str(v) if v > 0 else '0' for v in b.qsub[r])
    return '/'.join(out) + '/'


# ---------------------------------------------------------------------------
# 3. URL codec for the instance (variety-common/Encode.js decodeBorder/encodeBorder;
#    country.js Encode.decodePzpr: for "nothing" the body is the border bits only)
# ---------------------------------------------------------------------------
def decode_url_body(cols, rows, body):
    """URL form is  nothing/<cols>/<rows>/<body>  (COLS first).  Body: base-32 digits,
    5 edges per digit, most significant bit first: the (cols-1)*rows edges between
    horizontal neighbours in row-major order, then (new digit) the cols*(rows-1) edges
    between vertical neighbours in row-major order."""
    b = Board(rows, cols)
    nv, nh = (cols - 1) * rows, cols * (rows - 1)
    pos1 = min((nv + 4) // 5, len(body))
    pos2 = min((nh + 4) // 5 + pos1, len(body))
    k = 0
    for ch in body[:pos1]:
        val = int(ch, 32)
        for w in (16, 8, 4, 2, 1):
            if k < nv:
                b.vq[k // (cols - 1)][k % (cols - 1)] = 1 if val & w else 0
                k += 1
    k = 0
    for ch in body[pos1:pos2]:
        val = int(ch, 32)
        for w in (16, 8, 4, 2, 1):
            if k < nh:
                b.hq[k // cols][k % cols] = 1 if val & w else 0
                k += 1
    return b


def encode_url_body(b):
    digits = '0123456789abcdefghijklmnopqrstuv'

    def pack(bits):
        out = ''
        for i in range(0, len(bits), 5):
            chunk = bits[i:i + 5]
            out += digits[sum(v * w for v, w in zip(chunk, (16, 8, 4, 2, 1)))]
        return out

    v = [x for r in range(b.rows) for x in b.vq[r]]
    h = [x for r in range(b.rows - 1) for x in b.hq[r]]
    return '%d/%d/%s' % (b.cols, b.rows, pack(v) + pack(h))


# ---------------------------------------------------------------------------
# 4. The specification, executable (rules V1..V7 of nothing.md, in the engine's order)
# ---------------------------------------------------------------------------
def degrees(b):
    """deg(cell) = number of the cell's (at most 4) edges that carry a line (value > 0).
    This is the engine's cell.lcnt (LineManager.js resetLineCount/incdecLineCount)."""
    d = [[0] * b.cols for _ in range(b.rows)]
    for r in range(b.rows):
        for c in range(b.cols - 1):
            if b.vl[r][c] > 0:
                d[r][c] += 1
                d[r][c + 1] += 1
    for r in range(b.rows - 1):
        for c in range(b.cols):
            if b.hl[r][c] > 0:
                d[r][c] += 1
                d[r + 1][c] += 1
    return d


def regions(b):
    """Regions = connected components of the cells, two orthogonal neighbours being joined
    when the edge between them has no region border (AreaManager.js AreaRoomGraph).

    The partition is all the specification needs.  The ORDER (of the regions, and of the
    cells inside a region) reproduces what the engine builds when it opens a file
    (GraphBase.js rebuild/rebuild2/searchGraph/searchSingle with AreaGraphBase
    setEdgeByNodeObj): regions by smallest cell in row-major order; inside a region an
    explicit-stack search that pushes the neighbours up, left, right, down and pops the
    last one pushed.  Only the choice of the FIRST reported failure can depend on it
    (see rule V4, note), never acceptance."""
    region_of = [[-1] * b.cols for _ in range(b.rows)]
    out = []
    for r0 in range(b.rows):
        for c0 in range(b.cols):
            if region_of[r0][c0] != -1:
                continue
            idx, cells, stack = len(out), [], [(r0, c0)]
            while stack:
                r, c = stack.pop()
                if region_of[r][c] != -1:
                    continue
                region_of[r][c] = idx
                cells.append((r, c))
                if r > 0 and b.hq[r - 1][c] == 0:
                    stack.append((r - 1, c))
                if c > 0 and b.vq[r][c - 1] == 0:
                    stack.append((r, c - 1))
                if c < b.cols - 1 and b.vq[r][c] == 0:
                    stack.append((r, c + 1))
                if r < b.rows - 1 and b.hq[r][c] == 0:
                    stack.append((r + 1, c))
            out.append(cells)
    return out, region_of


def crossing_count(b, cells):
    """V3 counter (country.js checkRoomPassOnce): over the cells of the region and their
    four sides, the number of sides whose edge is a region border (ques == 1) AND carries
    a line (line == 1).  An edge with both of its cells in the region counts twice."""
    n = 0
    for r, c in cells:
        if r > 0 and b.hq[r - 1][c] == 1 and b.hl[r - 1][c] == 1:
            n += 1
        if r < b.rows - 1 and b.hq[r][c] == 1 and b.hl[r][c] == 1:
            n += 1
        if c > 0 and b.vq[r][c - 1] == 1 and b.vl[r][c - 1] == 1:
            n += 1
        if c < b.cols - 1 and b.vq[r][c] == 1 and b.vl[r][c] == 1:
            n += 1
    return n


def line_components(b, deg):
    """Number of connected components of the graph (cells with deg > 0, line edges)."""
    seen, n = set(), 0
    for r0 in range(b.rows):
        for c0 in range(b.cols):
            if deg[r0][c0] == 0 or (r0, c0) in seen:
                continue
            n += 1
            stack = [(r0, c0)]
            while stack:
                r, c = stack.pop()
                if (r, c) in seen:
                    continue
                seen.add((r, c))
                if r > 0 and b.hl[r - 1][c] > 0:
                    stack.append((r - 1, c))
                if r < b.rows - 1 and b.hl[r][c] > 0:
                    stack.append((r + 1, c))
                if c > 0 and b.vl[r][c - 1] > 0:
                    stack.append((r, c - 1))
                if c < b.cols - 1 and b.vl[r][c] > 0:
                    stack.append((r, c + 1))
    return n


class _State(object):
    """What the rules look at, computed once per board."""

    def __init__(self, b):
        self.b = b
        self.deg = degrees(b)
        self.regions, self.region_of = regions(b)

    def cells_with_degree(self, k):
        return [(r, c) for r in range(self.b.rows) for c in range(self.b.cols)
                if self.deg[r][c] == k]


# Each rule returns its list of witnesses; an empty list means the rule holds.

def rule_v1(s):
    """V1  No cell has degree 3.            (Answer.js checkBranchLine -> checkLineCount)"""
    return s.cells_with_degree(3)


def rule_v2(s):
    """V2  No cell has degree 4.            (Answer.js checkCrossLine -> checkLineCount)"""
    return s.cells_with_degree(4)


def rule_v3(s):
    """V3  Every region has crossing count <= 2.        (country.js checkRoomPassOnce)
    Witnesses: (region index, count)."""
    counts = [(i, crossing_count(s.b, cells)) for i, cells in enumerate(s.regions)]
    return [(i, n) for i, n in counts if n > 2]


def rule_v4(s):
    """V4  No region has both a degree-2 cell and a degree-0 cell.
                                                  (country.js checkRegionFullyVisited)
    Written like the engine, early exit included: the scan of a region stops at the first
    cell of degree 1, 3 or 4, and a region scanned that far is not reported by this rule.
    Witnesses: region indices."""
    bad = []
    for i, cells in enumerate(s.regions):
        used = empty = other = False
        for r, c in cells:
            if other or (used and empty):
                break
            if s.deg[r][c] == 0:
                empty = True
            elif s.deg[r][c] == 2:
                used = True
            else:
                other = True
        if used and empty and not other:
            bad.append(i)
    return bad


def rule_v5(s):
    """V5  No two edge-adjacent regions are both unused (all cells of degree 0).
       (country.js checkSideAreaUnused, Answer.js checkSideAreaSize,
        AreaManager.js getSideAreaInfo)   Witnesses: pairs of region indices."""
    b, region_of = s.b, s.region_of
    unused = [all(s.deg[r][c] == 0 for r, c in cells) for cells in s.regions]
    pairs = set()
    for r in range(b.rows):
        for c in range(b.cols - 1):
            pairs.add((region_of[r][c], region_of[r][c + 1]))
    for r in range(b.rows - 1):
        for c in range(b.cols):
            pairs.add((region_of[r][c], region_of[r + 1][c]))
    return sorted(set((min(p), max(p)) for p in pairs
                      if p[0] != p[1] and unused[p[0]] and unused[p[1]]))


def rule_v6(s):
    """V6  No cell has degree 1.            (Answer.js checkDeadendLine -> checkLineCount)"""
    return s.cells_with_degree(1)


def rule_v7(s):
    """V7  At most one connected component of lines.   (Answer.js checkOneLoop ->
    checkOneLineBase)   Witness: the number of components."""
    n = line_components(s.b, s.deg)
    return [n] if n > 1 else []


# The engine's checklist for this genre, in its order (country.js "AnsCheck@nothing#1"):
# (specification rule, engine check function, engine failure code, implementation)
CHECKLIST = [
    ('V1', 'checkBranchLine', 'lnBranch', rule_v1),
    ('V2', 'checkCrossLine', 'lnCross', rule_v2),
    ('V3', 'checkRoomPassOnce', 'bkPassTwice', rule_v3),
    ('V4', 'checkRegionFullyVisited', 'bkLineNe', rule_v4),
    ('V5', 'checkSideAreaUnused', 'cbNoLine', rule_v5),
    ('V6', 'checkDeadendLine', 'lnDeadEnd', rule_v6),
    ('V7', 'checkOneLoop', 'lnPlLoop', rule_v7),
]


def validate(b):
    """Return the failing rules as a list of (rule, code, witnesses), in checklist order.
    An empty list means the answer is accepted (the engine reports "Complete!").  The
    first entry is what the engine reports first when its "Check" button is used."""
    state = _State(b)
    fails = []
    for rule, _check, code, fn in CHECKLIST:
        witnesses = fn(state)
        if witnesses:
            fails.append((rule, code, witnesses))
    return fails


# ---------------------------------------------------------------------------
# 5. Helpers: small boards, exhaustive search, drawing
# ---------------------------------------------------------------------------
def board_from_regions(region_rows, extra_borders=(), loop=None, segments=()):
    """Board from a letter grid (edge is a border where the letters differ), optional
    extra borders [(cellA, cellB), ...], a closed loop given as a cyclic list of cells,
    and/or loose line segments [(cellA, cellB), ...]."""
    rows, cols = len(region_rows), len(region_rows[0])
    b = Board(rows, cols)
    for r in range(rows):
        for c in range(cols):
            if c + 1 < cols and region_rows[r][c] != region_rows[r][c + 1]:
                b.vq[r][c] = 1
            if r + 1 < rows and region_rows[r][c] != region_rows[r + 1][c]:
                b.hq[r][c] = 1
    for a, c in extra_borders:
        b.set_border(a, c)
    if loop:
        for i in range(len(loop)):
            b.set_line(loop[i], loop[(i + 1) % len(loop)])
    for a, c in segments:
        b.set_line(a, c)
    return b


def board_from_tikz(size, boundaries, path):
    """Board from TikZ data: boundary segments between grid points (x right, y up) and a
    path through cell centres (x+0.5, y+0.5)."""
    width, height = size
    b = Board(height, width)

    def cell(x, y):                 # cell whose lower-left grid point is (x, y)
        return (height - 1 - y, x)

    for (x1, y1), (x2, y2) in boundaries:
        if y1 == y2:                # horizontal segment at height y1
            for x in range(min(x1, x2), max(x1, x2)):
                if 0 < y1 < height:
                    b.set_border(cell(x, y1 - 1), cell(x, y1))
        elif x1 == x2:              # vertical segment at abscissa x1
            for y in range(min(y1, y2), max(y1, y2)):
                if 0 < x1 < width:
                    b.set_border(cell(x1 - 1, y), cell(x1, y))
        else:
            raise ValueError("boundary segment is not axis-parallel")
    pts = [(int(x - 0.5), int(y - 0.5)) for x, y in path]
    for (x1, y1), (x2, y2) in zip(pts, pts[1:]):
        dx = (x2 > x1) - (x2 < x1)
        dy = (y2 > y1) - (y2 < y1)
        if dx != 0 and dy != 0:
            raise ValueError("path segment is not axis-parallel")
        x, y = x1, y1
        while (x, y) != (x2, y2):
            b.set_line(cell(x, y), cell(x + dx, y + dy))
            x, y = x + dx, y + dy
    return b


def simple_cycles(rows, cols):
    """Every simple cycle of the rows x cols grid graph, as a frozenset of edges.
    (Each cycle is found from its smallest cell, in both directions; the set removes
    the duplicate.)"""
    found = set()

    def nbrs(r, c):
        if r > 0:
            yield (r - 1, c)
        if r < rows - 1:
            yield (r + 1, c)
        if c > 0:
            yield (r, c - 1)
        if c < cols - 1:
            yield (r, c + 1)

    for start in [(r, c) for r in range(rows) for c in range(cols)]:
        path, on_path = [start], {start}

        def extend():
            last = path[-1]
            for nxt in nbrs(*last):
                if nxt == start and len(path) >= 4:
                    cyc = path + [start]
                    found.add(frozenset(Board.edge_between(a, b)
                                        for a, b in zip(cyc, cyc[1:])))
                elif nxt > start and nxt not in on_path:
                    path.append(nxt)
                    on_path.add(nxt)
                    extend()
                    path.pop()
                    on_path.discard(nxt)

        extend()
    return found


def all_valid_answers(b):
    """Every answer the specification accepts for the instance of board b.
    V1, V2, V6, V7 leave only the empty answer and single simple cycles as candidates,
    so it is enough to test those."""
    keep = (b.vl, b.hl)
    answers = []
    try:
        for edges in [frozenset()] + sorted(simple_cycles(b.rows, b.cols), key=sorted):
            b.clear_lines()
            for kind, r, c in edges:
                (b.vl if kind == 'v' else b.hl)[r][c] = 1
            if not validate(b):
                answers.append(edges)
    finally:
        b.vl, b.hl = keep
    return answers


def draw(b):
    deg = degrees(b)
    out = ['+' + '---+' * b.cols]
    for r in range(b.rows):
        s = '|'
        for c in range(b.cols):
            lf = c > 0 and b.vl[r][c - 1] > 0
            rt = c < b.cols - 1 and b.vl[r][c] > 0
            s += ('-' if lf else ' ') + ' *oTX'[deg[r][c]] + ('-' if rt else ' ')
            if c < b.cols - 1:
                s += '|' if b.vq[r][c] == 1 else ('-' if rt else ' ')
        out.append(s + '|')
        if r < b.rows - 1:
            s = '+'
            for c in range(b.cols):
                dn = b.hl[r][c] > 0
                if b.hq[r][c] == 1:
                    s += '-' + ('|' if dn else '-') + '-+'
                else:
                    s += ' ' + ('|' if dn else ' ') + ' +'
            out.append(s)
    out.append('+' + '---+' * b.cols)
    return '\n'.join('    ' + ln for ln in out)


# ---------------------------------------------------------------------------
# 6. Fixture file (text parsing only; the JavaScript is never executed)
# ---------------------------------------------------------------------------
def parse_fixture_js(text):
    url = re.search(r'url:\s*"([^"]*)"', text).group(1)
    body = re.search(r'failcheck:\s*\[(.*?)\]\s*,\s*inputs:', text, re.S).group(1)
    items = re.findall(r'\[\s*(null|"[^"]*")\s*,\s*"([^"]*)"\s*\]', body)
    failcheck = [(None if a == 'null' else a.strip('"'), s) for a, s in items]
    result = re.search(r'result:\s*"([^"]*)"', text, re.S).group(1)
    return url, failcheck, result


def project_file(*parts):
    here = os.path.dirname(os.path.abspath(__file__))
    return os.path.normpath(os.path.join(here, '..', '..', *parts))


def parse_paper_example(tex):
    """Re-read the worked example from main.tex (subsection "All or Nothing")."""
    start = tex.index(r'\subsection{All or Nothing}')
    sec = tex[start:tex.index(r'\caption{An All or Nothing instance', start)]
    macro = sec[sec.index(r'\newcommand{\drawcommonboundaries}'):sec.index(r'\begin{tikzpicture}')]
    num = r'\(\s*([0-9.]+)\s*,\s*([0-9.]+)\s*\)'
    bounds = [((int(a), int(b)), (int(c), int(d)))
              for a, b, c, d in re.findall(r'\\draw\s*' + num + r'\s*--\s*' + num + r'\s*;', macro)]
    w, h = re.search(r'\\draw\s*\(0,0\)\s*rectangle\s*\((\d+),(\d+)\)', macro).groups()
    pathsrc = re.search(r'\\draw\[pathstyle\](.*?);', sec, re.S).group(1)
    path = [(float(x), float(y)) for x, y in re.findall(num, pathsrc)]
    return (int(w), int(h)), bounds, path


# ---------------------------------------------------------------------------
# 7. Edge cases of section 4 of the specification (what the SPECIFICATION says;
#    these are not engine test results)
# ---------------------------------------------------------------------------
def edge_cases():
    ring4 = [(0, 0), (0, 1), (1, 1), (1, 0)]
    cases = []

    def add(name, board):
        cases.append((name, board))

    add('E1  1x1 board, one region, empty answer', board_from_regions(["A"]))
    add('E2  2x2 board, one region, empty answer', board_from_regions(["AA", "AA"]))
    add('E3  2x2 board, one region, the 4-cell loop', board_from_regions(["AA", "AA"], loop=ring4))
    add('E4  2x2 board, two regions (left|right column), empty answer',
        board_from_regions(["AB", "AB"]))
    add('E5  2x3 board, regions A=2x2 block, B=right column; loop inside A only',
        board_from_regions(["AAB", "AAB"], loop=ring4))
    add('E6  2x4 board, regions A=2x2 block, B, C = columns; loop inside A only',
        board_from_regions(["AABC", "AABC"], loop=ring4))
    add('E7  4x4 board, unused one-cell regions B and C touch only at a corner',
        board_from_regions(["AAAD", "ABAA", "AACA", "EAAA"],
                           loop=[(0, 0), (0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 3),
                                 (3, 2), (3, 1), (2, 1), (2, 0), (1, 0)]))
    add('E8  2x2 board, one region with one inner border (0,0)|(0,1); the 4-cell loop',
        board_from_regions(["AA", "AA"], extra_borders=[((0, 0), (0, 1))], loop=ring4))
    add('E9  2x3 board, one region with inner borders (0,0)|(0,1) and (0,1)|(0,2); the 6-cell loop',
        board_from_regions(["AAA", "AAA"],
                           extra_borders=[((0, 0), (0, 1)), ((0, 1), (0, 2))],
                           loop=[(0, 0), (0, 1), (0, 2), (1, 2), (1, 1), (1, 0)]))
    add('E10 2x3 board, one region, open path (0,1)-(1,1)-(1,2)-(0,2)',
        board_from_regions(["AAA", "AAA"],
                           segments=[((0, 1), (1, 1)), ((1, 1), (1, 2)), ((1, 2), (0, 2))]))
    add('E11 2x3 board, one region, open path (0,0)-(1,0)-(1,1)-(0,1) (mirror image of E10)',
        board_from_regions(["AAA", "AAA"],
                           segments=[((0, 0), (1, 0)), ((1, 0), (1, 1)), ((1, 1), (0, 1))]))
    add('E12 3x3 board, ring region A and centre cell B; loop round the ring',
        board_from_regions(["AAA", "ABA", "AAA"],
                           loop=[(0, 0), (0, 1), (0, 2), (1, 2), (2, 2), (2, 1), (2, 0), (1, 0)]))
    add('E13 1x2 board, two one-cell regions, empty answer', board_from_regions(["AB"]))
    return cases


# ---------------------------------------------------------------------------
# 8. Self-tests of this script (option --self-test).  They test the script and the
#    derivations of the specification against each other, not the engine.
# ---------------------------------------------------------------------------
def _random_instance(rng, rows, cols, p):
    b = Board(rows, cols)
    for r in range(rows):
        for c in range(cols - 1):
            b.vq[r][c] = 1 if rng.random() < p else 0
    for r in range(rows - 1):
        for c in range(cols):
            b.hq[r][c] = 1 if rng.random() < p else 0
    return b


def _all_edges(b):
    return ([('v', r, c) for r in range(b.rows) for c in range(b.cols - 1)]
            + [('h', r, c) for r in range(b.rows - 1) for c in range(b.cols)])


def _ends(edge):
    kind, r, c = edge
    return ((r, c), (r, c + 1)) if kind == 'v' else ((r, c), (r + 1, c))


def _engine_rebuild_port(b):
    """Line-by-line port of the engine's region rebuild, without any simplification:
    GraphBase.rebuild2 (branch without linkgroup), AreaGraphBase.setEdgeByNodeObj /
    removeEdgeByNodeObj / addEdgeByNodeObj, GraphBase.createNode / deleteNode / addEdge /
    removeEdge, GraphBase.searchGraph / searchSingle.  A node is [cell, neighbour list,
    component]."""
    cells = [(r, c) for r in range(b.rows) for c in range(b.cols)]   # board.cell, id order
    roomnodes = dict((x, []) for x in cells)
    modify = []                                                      # graph.modifyNodes

    def is_border(x, y):
        kind, r, c = Board.edge_between(x, y)
        return (b.vq if kind == 'v' else b.hq)[r][c] > 0

    def dir4(x):                                 # cell.getdir4clist: top, bottom, left, right
        r, c = x
        return [(rr, cc) for rr, cc in ((r - 1, c), (r + 1, c), (r, c - 1), (r, c + 1))
                if 0 <= rr < b.rows and 0 <= cc < b.cols]

    def create_node(x):
        node = [x, [], None]
        roomnodes[x].append(node)
        modify.append(node)

    def set_edge_by_node_obj(x):
        if roomnodes[x]:                         # removeEdgeByNodeObj
            node1 = roomnodes[x][0]
            for y in dir4(x):
                node2 = roomnodes[y][0]
                if any(n is node2 for n in node1[1]):            # removeEdge
                    node1[1][:] = [n for n in node1[1] if n is not node2]
                    node2[1][:] = [n for n in node2[1] if n is not node1]
            roomnodes[x][:] = [n for n in roomnodes[x] if n is not node1]   # deleteNode
            modify[:] = [n for n in modify if n is not node1]
        create_node(x)                           # addEdgeByNodeObj
        node1 = roomnodes[x][0]
        for y in dir4(x):
            if is_border(x, y):
                continue
            node2 = roomnodes[y][0]
            if not any(n is node2 for n in node1[1]):            # addEdge
                node1[1].append(node2)
                node2[1].append(node1)

    for x in cells:                              # rebuild2, first loop
        create_node(x)
    for x in cells:                              # rebuild2, second loop
        set_edge_by_node_obj(x)
    components = []                              # searchGraph
    for start in modify:
        if start[2] is not None:
            continue
        comp = []
        components.append(comp)
        stack = [start]                          # searchSingle
        while stack:
            node = stack.pop()
            if node[2] is not None:
                continue
            node[2] = comp
            comp.append(node[0])
            stack.extend(node[1])
    return components


def _closed_form(b, edges):
    """Section 3.4 of the specification, written without using validate() or regions()."""
    cells = [(r, c) for r in range(b.rows) for c in range(b.cols)]
    parent = dict((x, x) for x in cells)

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def is_border(e):
        kind, r, c = e
        return (b.vq if kind == 'v' else b.hq)[r][c] == 1

    for e in _all_edges(b):
        if not is_border(e):
            x, y = _ends(e)
            parent[find(x)] = find(y)
    reg = dict((x, find(x)) for x in cells)
    names = set(reg.values())
    if not edges:
        return len(names) == 1                                   # case (a)
    adj = {}
    for e in edges:
        x, y = _ends(e)
        adj.setdefault(x, []).append(y)
        adj.setdefault(y, []).append(x)
    if any(len(v) != 2 for v in adj.values()):
        return False
    start = next(iter(adj))
    seen, stack = {start}, [start]
    while stack:
        for y in adj[stack.pop()]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    if len(seen) != len(adj):
        return False                                             # not one simple cycle
    touched = set(reg[x] for x in adj)
    for name in names:
        members = [x for x in cells if reg[x] == name]
        if sum(x in adj for x in members) not in (0, len(members)):
            return False                                         # (i)
        cross = 0
        for e in edges:
            inside = [reg[x] == name for x in _ends(e)]
            if inside[0] != inside[1]:
                cross += 1
            elif inside[0] and is_border(e):
                cross += 2
        if cross > 2:
            return False                                         # (ii)
    for e in _all_edges(b):
        x, y = _ends(e)
        if reg[x] != reg[y] and reg[x] not in touched and reg[y] not in touched:
            return False                                         # (iii)
    return True


def _cycles_by_faces(rows, cols):
    """Independent enumeration of the simple cycles: every simple cycle of a grid graph is
    the mod-2 sum of the unit squares it encloses."""
    faces = [frozenset([('v', r, c), ('v', r + 1, c), ('h', r, c), ('h', r, c + 1)])
             for r in range(rows - 1) for c in range(cols - 1)]
    out = set()
    for mask in range(1, 1 << len(faces)):
        edges = set()
        for i, f in enumerate(faces):
            if mask >> i & 1:
                edges ^= f
        adj = {}
        for e in edges:
            x, y = _ends(e)
            adj.setdefault(x, []).append(y)
            adj.setdefault(y, []).append(x)
        if not adj or any(len(v) != 2 for v in adj.values()):
            continue
        start = next(iter(adj))
        seen, stack = {start}, [start]
        while stack:
            for y in adj[stack.pop()]:
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        if len(seen) == len(adj):
            out.add(frozenset(edges))
    return out


def self_tests():
    import random
    results = []

    # (1) region order of regions() == unsimplified port of the engine's rebuild
    rng = random.Random(20261118)
    n = bad = 0
    for _ in range(4000):
        b = _random_instance(rng, rng.randint(1, 7), rng.randint(1, 7),
                             rng.choice([0.1, 0.3, 0.5, 0.7, 0.9]))
        n += 1
        bad += regions(b)[0] != _engine_rebuild_port(b)
    results.append(('region order equals the port of the engine rebuild, %d random boards' % n,
                    bad == 0))

    # (2) closed form of section 3.4 == rules V1..V7, on ALL line sets of small boards
    rng = random.Random(7)
    sets = inner = bad = 0
    for _ in range(140):
        rows, cols = rng.choice([(1, 1), (1, 3), (2, 2), (2, 3), (3, 2), (2, 4), (3, 3)])
        b = _random_instance(rng, rows, cols, rng.choice([0.0, 0.2, 0.4, 0.6]))
        _, region_of = regions(b)
        inner += any((b.vq if e[0] == 'v' else b.hq)[e[1]][e[2]] == 1
                     and region_of[_ends(e)[0][0]][_ends(e)[0][1]]
                     == region_of[_ends(e)[1][0]][_ends(e)[1][1]] for e in _all_edges(b))
        edges = _all_edges(b)
        for mask in range(1 << len(edges)):
            chosen = frozenset(e for i, e in enumerate(edges) if mask >> i & 1)
            b.clear_lines()
            for kind, r, c in chosen:
                (b.vl if kind == 'v' else b.hl)[r][c] = 1
            sets += 1
            bad += (not validate(b)) != _closed_form(b, chosen)
    results.append(('closed form (3.4) equals V1..V7 on %d line sets, 140 boards, %d with inner borders'
                    % (sets, inner), bad == 0))

    # (3) the cycle enumerator used for the solution counts
    counts, ok = [], True
    for rows, cols in [(1, 4), (2, 2), (3, 3), (3, 4), (4, 4), (5, 5)]:
        a = simple_cycles(rows, cols)
        ok = ok and a == _cycles_by_faces(rows, cols)
        counts.append('%dx%d:%d' % (rows, cols, len(a)))
    results.append(('cycle enumerator equals the face-sum enumeration (%s)' % ', '.join(counts), ok))
    return results


# ---------------------------------------------------------------------------
# 9. Main
# ---------------------------------------------------------------------------
def main(argv):
    known = ('-v', '--verbose', '--edge-cases', '--self-test', '-h', '--help')
    if '-h' in argv or '--help' in argv or any(a.startswith('-') and a not in known for a in argv):
        print(__doc__.strip())
        return 0 if ('-h' in argv or '--help' in argv) else 2
    verbose = '-v' in argv or '--verbose' in argv
    paths = [a for a in argv if not a.startswith('-')]

    print('All or Nothing ("nothing"): fixture check of the specification research/rules/nothing.md')

    # ---- fixtures -------------------------------------------------------
    path = paths[0] if paths else project_file('references', 'pzprjs_excerpts', 'test_script', 'nothing.js')
    embedded = (EMBEDDED_URL, EMBEDDED_FAILCHECK, EMBEDDED_INPUT_RESULT)
    same = None
    if os.path.isfile(path):
        with open(path, encoding='utf-8') as fh:
            url, failcheck, input_result = parse_fixture_js(fh.read())
        same = (url, failcheck, input_result) == embedded
        shown = os.path.relpath(os.path.abspath(path), project_file())
        if shown.startswith('..'):
            shown = os.path.basename(path) + ' (a file outside the project)'
        print('fixtures: %d boards read from %s' % (len(failcheck), shown))
    else:
        url, failcheck, input_result = embedded
        print('fixtures: fixture file not found; using the copy embedded in this script (%d boards)'
              % len(failcheck))

    def show(code):
        return 'null (accepted)' if code is None else code

    agree = 0
    boards = []
    for i, (expected, text) in enumerate(failcheck):
        try:
            b = decode_pzprv3(text)[0]
            fails = validate(b)
        except Exception as exc:                       # a board this script cannot read
            boards.append(None)
            print('fixture %d: engine expects %-15s validator gives %-15s DISAGREE   [%s: %s]'
                  % (i, show(expected), 'no verdict', type(exc).__name__, exc))
            continue
        boards.append(b)
        got = fails[0][1] if fails else None
        agree += (got == expected)
        print('fixture %d: engine expects %-15s validator gives %-15s %s   [all failing rules: %s]'
              % (i, show(expected), show(got), 'AGREE' if got == expected else 'DISAGREE',
                 ', '.join('%s %s' % (f[0], f[1]) for f in fails) or 'none'))
        if verbose:
            print(draw(b))
            print('      regions: ' + '; '.join('%d=%s' % (k, ' '.join('(%d,%d)' % x for x in cells))
                                                for k, cells in enumerate(regions(b)[0])))
            for rule, code, wit in fails:
                print('      %s %s: %r' % (rule, code, wit))
    boards = [b for b in boards if b is not None]

    # ---- extra checks ---------------------------------------------------
    extra = []

    def check(name, ok):
        extra.append(bool(ok))
        print('extra check: %-58s %s' % (name, 'PASS' if ok else 'FAIL'))

    def note(name, detail):
        print('extra info : %-58s %s' % (name, detail))

    if same is not None:
        check('fixture file equals the copy embedded in this script', same)

    texts = [t for _, t in failcheck] + [input_result]
    try:
        decoded = [decode_pzprv3(t) for t in texts]
        ok = all(encode_pzprv3(d[0]) == t and not d[1]['rest'] for d, t in zip(decoded, texts))
    except Exception:
        ok = False
    check('decode -> encode reproduces all %d engine strings' % len(texts), ok)

    cols, rows, body = url.split('/')
    ub = decode_url_body(int(cols), int(rows), body)
    check('URL %s gives the borders of every fixture' % url,
          boards and all((ub.vq, ub.hq) == (b.vq, b.hq) for b in boards)
          and encode_url_body(ub) == url)

    # Engine input test: on a new 3x3 board, edit-mode strokes along the grid lines bx=2
    # and bx=4 (from by=0 to by=6), then a play-mode click on cell (1,1) and a right-drag
    # from cell (3,3) to cell (5,3).  The expected file must therefore show two full
    # vertical walls, three column regions, and the marks 1, 2, 2 on the columns.
    ib = decode_pzprv3(input_result)[0]
    check('input-test board: 3 column regions, marks 1|2|2',
          ib.vq == [[1, 1]] * 3 and ib.hq == [[0, 0, 0]] * 2
          and sorted(map(sorted, regions(ib)[0])) == [[(r, c) for r in range(3)] for c in range(3)]
          and ib.qsub == [[1, 2, 2]] * 3)

    accepted = [b for (e, _), b in zip(failcheck, boards) if e is None]
    if accepted:
        answers = all_valid_answers(accepted[0])
        check('engine test puzzle: accepted fixture is a valid answer',
              accepted[0].line_edges() in answers)
        note('engine test puzzle %s: number of valid answers' % url,
             '%d%s' % (len(answers), ' (the accepted fixture is the only one)'
                       if answers == [accepted[0].line_edges()] else ''))
        regs = regions(accepted[0])[0]
        note('engine test puzzle: regions / one-cell regions',
             '%d / %d' % (len(regs), sum(len(x) == 1 for x in regs)))

    ex = board_from_regions(INABA_EXAMPLE_REGIONS, loop=INABA_EXAMPLE_LOOP)
    check("inventor's 4x4 example: printed answer is valid", not validate(ex))
    answers = all_valid_answers(ex)
    note("inventor's 4x4 example: number of valid answers",
         '%d%s' % (len(answers), ' (the printed answer is the only one)'
                   if answers == [ex.line_edges()] else ''))

    paper = (PAPER_EXAMPLE_SIZE, PAPER_EXAMPLE_BOUNDARIES, PAPER_EXAMPLE_PATH)
    tex = project_file('references', 'paper_2510.21938_source', 'main.tex')
    if os.path.isfile(tex):
        with open(tex, encoding='utf-8') as fh:
            check('paper example: embedded TikZ data equals main.tex',
                  parse_paper_example(fh.read()) == paper)
    pb = board_from_tikz(*paper)
    check("paper's 5x5 example: printed answer is valid", not validate(pb))
    answers = all_valid_answers(pb)
    note("paper's 5x5 example: number of valid answers",
         '%d%s' % (len(answers), ' (the printed answer is one of them)'
                   if pb.line_edges() in answers else ''))
    if verbose:
        print("    inventor's example, printed answer:")
        print(draw(ex))
        print("    paper's example, printed answer:")
        print(draw(pb))

    # ---- edge cases -----------------------------------------------------
    if '--edge-cases' in argv:
        print('edge cases (what the SPECIFICATION says; these are not engine test results):')
        for name, b in edge_cases():
            fails = validate(b)
            verdict = 'accepted' if not fails else 'rejected, first %s %s [all: %s]' % (
                fails[0][0], fails[0][1], ', '.join(f[1] for f in fails))
            print('  %s -> %s' % (name, verdict))
            if verbose:
                print(draw(b))

    # ---- self-tests -----------------------------------------------------
    selfres = []
    if '--self-test' in argv:
        for name, ok in self_tests():
            selfres.append(ok)
            print('self-test  : %s %s' % (name, 'PASS' if ok else 'FAIL'))

    disagree = len(failcheck) - agree
    print('SUMMARY: fixtures checked=%d agree=%d disagree=%d; extra checks passed=%d/%d%s'
          % (len(failcheck), agree, disagree, sum(extra), len(extra),
             '; self-tests passed=%d/%d' % (sum(selfres), len(selfres)) if selfres else ''))
    return 0 if disagree == 0 and all(extra) and all(selfres) else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
