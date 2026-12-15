"""The level-k algorithm with running time polynomial in the NUMBER OF DIGITS of the base.

`restoration.solve` tries all n digits for every blank, so it needs time proportional to n^3
per column.  This module gets the same answers without ever enumerating digits (Section 5 of
research/bookworm/bookworm_in_p.md).

Idea.  Look at one column with cells a, b (addends) and s (sum).  Write
        e = a + b - s .
The column allows carry-in c and carry-out c' exactly when e = n*c' - c, that is
        e =  0   ->  (0, 0)        e = -1   ->  (1, 0)
        e =  n   ->  (0, 1)        e = n-1  ->  (1, 1)
and no pair for any other e.  So the written digits and the blanks of a column matter only
through the single integer e, and "what the column does" is a function of an integer that is
constant on a few intervals.  Filling the blanks of one level shifts e by a signed sum of
digits; counting (capped at 2) how many fillings land in each interval again gives a function
of an integer that is constant on a few intervals, whose break points can be written down
directly (function `capped_hits`).  Repeating this level by level gives, for every column,
its complete behaviour, in a number of arithmetic steps that does not depend on n.

A function Z -> objects that is constant on intervals is stored as a sorted list of
(lo, hi, value) with inclusive integer bounds; lo = None means minus infinity and hi = None
means plus infinity.  Only Python integers are used, so the base may be arbitrarily large.
"""
from __future__ import annotations

from .restoration import all_columns, check_instance, _initial, _accepting, CAP

SIGN = (1, 1, -1)           # the two addend cells count positively in e, the sum cell negatively


def base_pieces(n):
    """Level 0: the carry pair (carry in, carry out) allowed by a fully written column, as a
    function of e = a + b - s.  None means: no pair."""
    special = {-1: (1, 0), 0: (0, 0), n - 1: (1, 1), n: (0, 1)}
    pieces = []
    lo = None
    for x in sorted(special):
        if lo is None or lo <= x - 1:
            pieces.append((lo, x - 1, None))
        pieces.append((x, x, special[x]))
        lo = x + 1
    pieces.append((lo, None, None))
    return pieces


def capped_hits(lo, hi, dlo, dhi, r, x):
    """min(2, number of fillings w of r blank cells whose signed digit sum d(w) satisfies
    lo <= x + d(w) <= hi), where d(w) ranges over [dlo, dhi]  (Lemma 5 of the note).

    The signed sum takes every value in [dlo, dhi]; the two end values are taken once; for
    r >= 2 every value strictly between is taken at least twice; for r = 1 every value once.
      no hit            if x < lo - dhi or x > hi - dlo
      exactly one hit   if x = lo - dhi (only d = dhi fits) or x = hi - dlo (only d = dlo fits)
      in between        at least two hits, except that it is exactly one when r = 0, or when
                        r = 1 and the target interval is a single number.
    """
    if lo is not None:
        t1 = lo - dhi
        if x < t1:
            return 0
        if x == t1:
            return 1
    if hi is not None:
        t4 = hi - dlo
        if x > t4:
            return 0
        if x == t4:
            return 1
    if r >= 2:
        return 2
    if r == 1 and (lo is None or hi is None or lo < hi):
        return 2
    return 1


def lift(prev, dlo, dhi, r, level):
    """From the behaviour one level down (as a function of e with all blanks of this level
    filled in) to the behaviour at this level (as a function of e before filling them):
        x  ->  { (value, min(2, number of fillings w with prev(x + d(w)) = value)) }.
    At level 1 the value None ("no carry pair") is dropped: such fillings are not solutions.
    (Lemma 6 of the note.)"""
    live = [(lo, hi, val) for lo, hi, val in prev if not (level == 1 and val is None)]
    starts = set()
    for lo, hi, _ in live:
        if lo is not None:
            starts.add(lo - dhi)
            starts.add(lo - dhi + 1)
        if hi is not None:
            starts.add(hi - dlo)
            starts.add(hi - dlo + 1)
    starts = sorted(starts)
    if starts:
        bounds = [(None, starts[0] - 1)]
        bounds += [(starts[i], starts[i + 1] - 1) for i in range(len(starts) - 1)]
        bounds.append((starts[-1], None))
    else:
        bounds = [(None, None)]
    out = []
    for lo, hi in bounds:
        x = lo if lo is not None else (hi if hi is not None else 0)
        counts = {}
        for plo, phi, val in live:
            c = capped_hits(plo, phi, dlo, dhi, r, x)
            if c:
                counts[val] = min(CAP, counts.get(val, 0) + c)
        obj = frozenset(counts.items())
        if out and out[-1][2] == obj:
            out[-1] = (out[-1][0], hi, obj)
        else:
            out.append((lo, hi, obj))
    return out


def value_at(pieces, x):
    lo_i, hi_i = 0, len(pieces) - 1
    while lo_i < hi_i:
        mid = (lo_i + hi_i) // 2
        top = pieces[mid][1]
        if top is not None and top < x:
            lo_i = mid + 1
        else:
            hi_i = mid
    return pieces[lo_i][2]


def _level_shape(col, n, level):
    """(rows of the level's blanks, smallest signed sum, largest signed sum)."""
    rows = [r for r, c in enumerate(col) if c == ("b", level)]
    pos = sum(1 for r in rows if SIGN[r] > 0)
    neg = len(rows) - pos
    return rows, -(n - 1) * neg, (n - 1) * pos


def _digits_for(rows, n, d):
    """Digits for the blank cells in `rows` whose signed sum is d (which must be attainable)."""
    out = {}
    plus = [r for r in rows if SIGN[r] > 0]
    minus = [r for r in rows if SIGN[r] < 0]
    q = max(0, -d) if minus else 0
    p = d + q
    for r in minus:
        out[r] = q
    for r in plus:
        out[r] = min(p, n - 1)
        p -= out[r]
    assert p == 0 and all(0 <= v <= n - 1 for v in out.values())
    return out


class Fast:
    def __init__(self, inst, k):
        self.n = inst[0]
        self.k = k
        self.cols = all_columns(inst)
        self.profile_cache = {}
        self.apply_memo = {}
        self.max_pieces = 0

    def profile(self, col):
        """(e contributed by the written digits, behaviour one level below the top as pieces;
        for k = 1: the level-1 behaviour)."""
        hit = self.profile_cache.get(col)
        if hit is None:
            n = self.n
            k0 = sum(SIGN[r] * c[1] for r, c in enumerate(col) if c[0] == "d")
            pieces = base_pieces(n)
            for level in range(1, self.k if self.k >= 2 else 2):
                rows, dlo, dhi = _level_shape(col, n, level)
                pieces = lift(pieces, dlo, dhi, len(rows), level)
                self.max_pieces = max(self.max_pieces, len(pieces))
            hit = (k0, pieces)
            self.profile_cache[col] = hit
        return hit

    def apply(self, j, obj, state):
        """The step of the level-j machine for a column whose level-j behaviour is `obj`
        (the maps T_j of the note)."""
        key = (j, obj, state)
        hit = self.apply_memo.get(key)
        if hit is not None:
            return hit
        if j == 1:
            new = [0, 0]
            for (cin, cout), count in obj:
                if state[cin]:
                    new[cout] = min(CAP, new[cout] + count * state[cin])
            result = (new[0], new[1])
        else:
            new = {}
            for beta, count in obj:
                for sub, c in state:
                    nxt = self.apply(j - 1, beta, sub)
                    new[nxt] = min(CAP, new.get(nxt, 0) + count * c)
            result = frozenset(new.items())
        self.apply_memo[key] = result
        return result


def _rebuild(nodes, node):
    """Follow back-pointers (parent, column, digits) to the filling they describe."""
    filling = {}
    while node is not None:
        parent, ci, digits = nodes[node]
        for r, v in digits.items():
            filling[(ci, r)] = v
        node = parent
    return filling


def solve_fast(inst, k, stats=None):
    """Same answers as restoration.solve, in time polynomial in the number of columns and in
    the number of digits of the base (for fixed k).  Returns (answer, witness): for a
    yes-answer, a filling of the level-k blanks that makes the rest of the statement true
    (for k = 1: a valid filling of the whole puzzle)."""
    check_instance(inst, k)
    f = Fast(inst, k)
    n = f.n
    widest = 1
    witness = None
    nodes = []                                          # back-pointers: (parent node, column, digits of that column)
    if k == 1:
        state = (1, 0)
        example = {0: None}                             # carry -> node of one valid partial filling (None = empty filling)
        for ci, col in enumerate(f.cols):
            k0, pieces = f.profile(col)                 # pieces = level-1 behaviour
            beta = value_at(pieces, k0)
            rows, dlo, dhi = _level_shape(col, n, 1)
            new_example = {}
            for (cin, cout), _count in beta:
                if cin in example and cout not in new_example:
                    # some filling w of this column has  k0 + d(w) = n*cout - cin
                    nodes.append((example[cin], ci, _digits_for(rows, n, n * cout - cin - k0)))
                    new_example[cout] = len(nodes) - 1
            state = f.apply(1, beta, state)
            example = new_example
        answer = state[0] > 0
        assert answer == (0 in example)
        if answer:
            witness = _rebuild(nodes, example[0])
    else:
        reach = {_initial(k - 1): None}                 # state -> node of one filling that leads to it
        for ci, col in enumerate(f.cols):
            k0, pieces = f.profile(col)                 # behaviour at level k-1
            rows, dlo, dhi = _level_shape(col, n, k)
            options = []                                # (behaviour, one filling of the level-k blanks that produces it)
            for lo, hi, beta in pieces:
                x = k0 + dlo if lo is None else max(lo, k0 + dlo)
                top = k0 + dhi if hi is None else min(hi, k0 + dhi)
                if x <= top:
                    options.append((beta, _digits_for(rows, n, x - k0)))
            nxt = {}
            for beta, digits in options:
                for state, node in reach.items():
                    to = f.apply(k - 1, beta, state)
                    if to not in nxt:
                        nodes.append((node, ci, digits))
                        nxt[to] = len(nodes) - 1
            reach = nxt
            widest = max(widest, len(reach))
        answer = False
        for state, node in reach.items():
            if _accepting(k - 1, state):
                answer, witness = True, _rebuild(nodes, node)
                break
    if stats is not None:
        stats["widest_reachable_set"] = widest
        stats["max_pieces"] = f.max_pieces
        stats["distinct_columns"] = len(f.profile_cache)
    return answer, witness


def decide_fast(inst, k, stats=None):
    return solve_fast(inst, k, stats)[0]


def exactly_one_fast(inst, j):
    """EXISTS! v_j ... EXISTS! v_1 : valid   (all blanks of level <= j), without enumerating digits."""
    check_instance(inst, j)
    f = Fast(inst, j + 1)                               # profiles one level below a (non-existent) level j+1
    state = _initial(j)
    for col in f.cols:
        k0, pieces = f.profile(col)
        state = f.apply(j, value_at(pieces, k0), state)
    return _accepting(j, state)


def has_unique_solution_fast(inst):
    return exactly_one_fast(inst, 1)
