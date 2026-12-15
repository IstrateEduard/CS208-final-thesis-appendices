"""Unit tests for bookworm/fast.py.

1. `capped_hits` (Lemma 5 of the note) against direct enumeration, for bases 2 to 6 and all
   shapes of blank cells.
2. The column behaviour computed with intervals (Lemma 6) against its definition by
   enumeration of digits, for every pattern of cells (written digit / blank of level 1..4)
   in bases 2 to 9.  The behaviour is taken from `Fast.profile`, the function the solver
   uses, so the signs of the cells and the shape of the blanks are tested as well.  Also
   reports the largest number of intervals needed.
3. The contribution of the written digits of a column (x_i of the note) against a + b - s.

The signs of the three cells are written out here (MY_SIGN) and not imported from the code
under test.
"""
import os, sys, itertools
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
from bookworm.fast import capped_hits, value_at, Fast

MY_SIGN = (1, 1, -1)        # addend, addend, sum

# ---- 1. capped_hits ----
checked = 0
for n in (2, 3, 4, 5, 6):
    for signs in ((), (1,), (-1,), (1, 1), (1, -1), (1, 1, -1)):
        r = len(signs)
        dhi = (n - 1) * sum(1 for s in signs if s > 0)
        dlo = -(n - 1) * sum(1 for s in signs if s < 0)
        sums = [sum(s * w for s, w in zip(signs, ws)) for ws in itertools.product(range(n), repeat=r)]
        for lo in [None] + list(range(-8, 9)):
            for hi in list(range(-8, 9)) + [None]:
                if lo is not None and hi is not None and lo > hi:
                    continue
                for x in range(-18, 19):
                    true = min(2, sum(1 for d in sums if (lo is None or lo <= x + d) and (hi is None or x + d <= hi)))
                    assert capped_hits(lo, hi, dlo, dhi, r, x) == true, (n, signs, lo, hi, x)
                    checked += 1
print(f"ok  capped_hits agrees with enumeration on {checked} cases (bases 2 to 6)")

# ---- 2. column behaviour ----
def behaviour_by_definition(n, col, level, x):
    """Level-`level` behaviour of the column when the blanks of higher levels and the written
    digits contribute x to e: defined by enumerating the digits of the lower-level blanks."""
    if level == 0:
        return {-1: (1, 0), 0: (0, 0), n - 1: (1, 1), n: (0, 1)}.get(x)
    rows = [r for r, c in enumerate(col) if c == ("b", level)]
    counts = {}
    for ws in itertools.product(range(n), repeat=len(rows)):
        sub = behaviour_by_definition(n, col, level - 1, x + sum(MY_SIGN[r] * w for r, w in zip(rows, ws)))
        if level == 1 and sub is None:
            continue
        counts[sub] = min(2, counts.get(sub, 0) + 1)
    return frozenset(counts.items())

checked = 0
biggest = {}
for n in range(2, 10):
    cell_opts = [("d", 0)] + [("b", j) for j in (1, 2, 3, 4)]      # written digits only shift x, so one digit is enough
    for col in itertools.product(cell_opts, repeat=3):
        for level in (1, 2, 3, 4):
            # Fast(inst, level + 1).profile gives the behaviour of level `level`
            # (for a solver at level 1 the profile is the level-1 behaviour as well)
            k0, pieces = Fast((n, (col,), ("d", 0)), level + 1).profile(col)
            assert k0 == 0
            biggest[n] = max(biggest.get(n, 0), len(pieces))
            for x in range(-3 * n - 3, 3 * n + 4):
                assert value_at(pieces, x) == behaviour_by_definition(n, col, level, x), (n, col, level, x)
                checked += 1
        k0, pieces = Fast((n, (col,), ("d", 0)), 1).profile(col)
        assert all(value_at(pieces, x) == behaviour_by_definition(n, col, 1, x) for x in range(-3 * n - 3, 3 * n + 4)), (n, col)
print(f"ok  column behaviour by intervals agrees with the definition on {checked} (base, column, level, e) cases")
print(f"    largest number of intervals for one column, by base: {biggest}")

# ---- 3. written digits ----
checked = 0
for n in (2, 3, 5, 10):
    for a, b, s_ in itertools.product(range(n), repeat=3):
        col = (("d", a), ("d", b), ("d", s_))
        assert Fast((n, (col,), ("d", 0)), 2).profile(col)[0] == a + b - s_, (n, col)
        col = (("d", a), ("b", 1), ("d", s_))
        assert Fast((n, (col,), ("d", 0)), 2).profile(col)[0] == a - s_, (n, col)
        col = (("b", 2), ("d", b), ("b", 1))
        assert Fast((n, (col,), ("d", 0)), 2).profile(col)[0] == b, (n, col)
        checked += 3
print(f"ok  contribution of the written digits agrees with a + b - s on {checked} columns")
print("ALL PASS")
