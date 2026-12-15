"""Round-3 referee, lens "the rewritten code": shared helpers.

Nothing in this file imports bookworm/fast.py's logic for CHECKING; bookworm is imported only
as the program under test (solve_fast, exactly_one_fast) and for the instance constructors.

Encoding used by the checkers (that of ref_impl.py / section5_impl.py):
  cell: int d >= 0 = written digit; -j = blank of level j;
  allcols: list of (a, b, s), least significant first, INCLUDING the boundary column (0, 0, top).
"""
import os, sys, importlib.util
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(HERE))))
VER = os.path.dirname(HERE)
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


s5 = _load("section5_impl", os.path.join(VER, "round2", "section5_impl.py"))
ref = _load("ref_impl", os.path.join(VER, "ref_impl.py"))

from bookworm.restoration import make, D, B, all_columns          # constructors only
from bookworm import restoration as proj
from bookworm import fast as projfast


# ------------------------------------------------------------------ conversions
def to_inst(n, allcols):
    """ints -> the project's instance."""
    def cell(x):
        return ("d", x) if x >= 0 else ("b", -x)
    cols = [tuple(cell(x) for x in col) for col in allcols[:-1]]
    last = allcols[-1]
    assert last[0] == 0 and last[1] == 0
    return make(n, cols, cell(last[2]))


def to_ints(inst):
    return [tuple(c[1] if c[0] == "d" else -c[1] for c in col) for col in all_columns(inst)]


# ------------------------------------------------------------------ my own definition
def valid_int(n, cells):
    """All cells digits in range and (addend 1) + (addend 2) = (sum incl. top), as integers.
    Horner from the most significant column; no carries are computed."""
    tot = 0
    for col in reversed(cells):
        for x in col:
            if not (isinstance(x, int) and 0 <= x < n):
                return False
        tot = tot * n + (col[0] + col[1] - col[2])
    return tot == 0 and cells[-1][0] == 0 and cells[-1][1] == 0


def my_solutions(n, allcols):
    """All valid complete fillings as dicts (i, row) -> digit (column-by-column search)."""
    m = len(allcols)
    out = []
    cur = {}

    def rec(i, c):
        if i == m:
            if c == 0:
                out.append(dict(cur))
            return
        col = allcols[i]
        bl = [r for r in range(3) if col[r] < 0]
        for w in product(range(n), repeat=len(bl)):
            d = list(col)
            for r, y in zip(bl, w):
                d[r] = y
            t = d[0] + d[1] + c
            if t % n != d[2]:
                continue
            for r, y in zip(bl, w):
                cur[(i, r)] = y
            rec(i + 1, t // n)
        for r in bl:
            cur.pop((i, r), None)

    rec(0, 0)
    return out


def my_statement(n, allcols, j, sols=None):
    """S_j = EX! v_j ... EX! v_1 : valid, for an instance without blanks of level > j
    (j = 0: plain validity).  From the solution set, quantifier by quantifier."""
    if sols is None:
        sols = my_solutions(n, allcols)
    pos = {h: [(i, r) for i, col in enumerate(allcols) for r in range(3) if col[r] == -h] for h in range(1, j + 1)}

    def uniq(h, ss):
        # number of fillings of the level-h blanks (among those that occur) with S_{h-1} true
        if h == 0:
            return len(ss) >= 1
        groups = {}
        for s in ss:
            groups.setdefault(tuple(s[p] for p in pos[h]), []).append(s)
        good = 0
        for g in groups.values():
            if uniq(h - 1, g):
                good += 1
        return good == 1

    return uniq(j, sols)


def my_brute(n, allcols, k):
    """The level-k statement EX v_k EX! v_{k-1} ... EX! v_1 : valid."""
    sols = my_solutions(n, allcols)
    if k == 1:
        return len(sols) >= 1
    posk = [(i, r) for i, col in enumerate(allcols) for r in range(3) if col[r] == -k]
    groups = {}
    for s in sols:
        groups.setdefault(tuple(s[p] for p in posk), []).append(s)
    pos = {h: [(i, r) for i, col in enumerate(allcols) for r in range(3) if col[r] == -h] for h in range(1, k)}

    def uniq(h, ss):
        if h == 0:
            return len(ss) >= 1
        gr = {}
        for s in ss:
            gr.setdefault(tuple(s[p] for p in pos[h]), []).append(s)
        good = 0
        for g in gr.values():
            if uniq(h - 1, g):
                good += 1
        return good == 1

    for g in groups.values():
        if uniq(k - 1, g):
            return True
    return False


def my_literal(n, allcols, k):
    """Definition 5 evaluated literally: every quantifier enumerates ALL digit assignments,
    validity by integer arithmetic.  Very slow; used on a subsample only."""
    cells = [list(c) for c in allcols]
    pos = {h: [(i, r) for i, col in enumerate(allcols) for r in range(3) if col[r] == -h] for h in range(1, k + 1)}

    def count(h):
        c = 0
        for vals in product(range(n), repeat=len(pos[h])):
            for (i, r), v in zip(pos[h], vals):
                cells[i][r] = v
            if (valid_int(n, cells) if h == 1 else count(h - 1) == 1):
                c += 1
        return c

    return count(k) >= 1


# ------------------------------------------------------------------ checking a returned filling
def structure_ok(n, allcols, k, w):
    """keys are exactly the level-k blanks, values are Python ints in 0..n-1."""
    want = {(i, r) for i, col in enumerate(allcols) for r in range(3) if col[r] == -k}
    if w is None or set(w.keys()) != want:
        return False
    return all(type(v) is int and 0 <= v < n for v in w.values())


def apply(allcols, w):
    cols = [list(c) for c in allcols]
    for (i, r), y in w.items():
        cols[i][r] = y
    return [tuple(c) for c in cols]


def check_filling(n, allcols, k, w, oracle):
    """oracle(n, filled, j) must decide S_j for j >= 1.  Level 1 uses integer arithmetic."""
    if not structure_ok(n, allcols, k, w):
        return False
    filled = apply(allcols, w)
    if k == 1:
        return valid_int(n, filled)
    return oracle(n, filled, k - 1)


def oracle_brute(n, filled, j):
    return my_statement(n, filled, j)


def oracle_tower(n, filled, j):
    # level-(j+1) problem without level-(j+1) blanks is S_j   (round-1 referee's Section 4 program)
    return ref.tower_decide(n, filled, j + 1)


def oracle_s5(n, filled, j):
    return s5.statement5(n, filled, j)


# ------------------------------------------------------------------ generators
def rand_instance(rng, n, m, k, p_digit, planted, edge=False, top_mode=None):
    """allcols (ints).  edge: written digits drawn from {0, 1, 2, n-3, n-2, n-1}."""
    def dig():
        if edge:
            return rng.choice([0, 1, 2, n - 3, n - 2, n - 1]) % n
        return rng.randrange(n)

    def blank():
        return -rng.randint(1, k)

    cols = []
    if planted:
        carry = 0
        for _ in range(m):
            a, b = dig(), dig()
            t = a + b + carry
            trip = (a, b, t % n)
            carry = t // n
            cols.append(tuple(x if rng.random() < p_digit else blank() for x in trip))
        top = carry
    else:
        for _ in range(m):
            cols.append(tuple(dig() if rng.random() < p_digit else blank() for _ in range(3)))
        top = rng.choice([0, 0, 1, dig()])
    r = rng.random()
    if top_mode == "blank" or (top_mode is None and r < 0.3):
        top = blank()
    cols.append((0, 0, top))
    return cols


def n_fillings(n, allcols):
    return n ** sum(1 for col in allcols for x in col if x < 0)


# ------------------------------------------------------------------ my own exact digit-free count (level 1)
def _tent_prefix(n, u):
    """sum of (n - |v|) over -(n-1) <= v <= u."""
    if u < -(n - 1):
        return 0
    if u <= 0:
        return (n + u) * (n + u + 1) // 2
    if u <= n - 1:
        return n * (n + 1) // 2 + u * n - u * (u + 1) // 2
    return n * n


def n_with_sum(n, A, S, t):
    """EXACT number of (y_1..y_A, z_1..z_S) in {0..n-1} with sum(y) - sum(z) = t  (A <= 2, S <= 1)."""
    if A == 0 and S == 0:
        return 1 if t == 0 else 0
    if A == 1 and S == 0:
        return 1 if 0 <= t <= n - 1 else 0
    if A == 0 and S == 1:
        return 1 if -(n - 1) <= t <= 0 else 0
    if A == 2 and S == 0:
        return min(t, 2 * n - 2 - t) + 1 if 0 <= t <= 2 * n - 2 else 0
    if A == 1 and S == 1:
        return n - abs(t) if abs(t) <= n - 1 else 0
    if A == 2 and S == 1:
        # sum over y in 0..n-1 of #{(y', z) : y' - z = t - y} = sum of tent(v) for v = t-(n-1) .. t
        return _tent_prefix(n, t) - _tent_prefix(n, t - n)
    raise ValueError


def my_count(n, allcols):
    """Exact number of valid fillings, every blank treated as a level-1 blank; no digit enumerated."""
    ways = [1, 0]
    for col in allcols:
        x = sum(v for v in col[:2] if v >= 0) - (col[2] if col[2] >= 0 else 0)
        A = sum(1 for v in col[:2] if v < 0)
        S = 1 if col[2] < 0 else 0
        new = [0, 0]
        for c in (0, 1):
            if ways[c]:
                for c2 in (0, 1):
                    new[c2] += ways[c] * n_with_sum(n, A, S, n * c2 - c - x)
        ways = new
    return ways[0]
