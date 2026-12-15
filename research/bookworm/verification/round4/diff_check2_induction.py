"""Round 4, check 2(a): the induction in "Size of the numbers" (Section 5.4), from the
definition of beta_j by enumeration of digits.  Nothing of bookworm/ is used in part A.

A. For bases 2..7, every pattern of cells (written / blank of level 1..4), j = 0..4:
   Dmin_j, Dmax_j = range of the signed sum of all blanks of levels 1..j.
   Claim of the induction: beta_j is constant on {x : x + Dmax_j <= -2} and on
   {x : x + Dmin_j >= n + 1}.  Checked on the window [-4n-8, 4n+8].
   Also: is the claim sharp (does the value change right outside the two sets)?
   Also: j = 1 (where "none" is not counted): the value on both sets is the zero function.
B. With bookworm.fast.lift (the program): end points of merged pieces within [-2n, 2n] and the
   numbers lo - dmax, lo - dmax + 1, hi - dmin, hi - dmin + 1 formed from merged pieces within
   [-4n, 4n], for the same patterns with levels up to 6 and bases up to 2^2000 + 1.
Run: python3 -B research/bookworm/verification/round4/diff_check2_induction.py
"""
import os, sys, itertools, functools
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))))
sys.path.insert(0, ROOT)
SIGN = (1, 1, -1)

def run_A():
    total = viol = 0
    sharp_lo = sharp_hi = 0
    zero_level1 = 0
    for n in range(2, 8):
        special = {-1: (1, 0), 0: (0, 0), n - 1: (1, 1), n: (0, 1)}
        for col in itertools.product(range(0, 5), repeat=3):      # 0 = written, 1..4 = blank of that level
            @functools.lru_cache(maxsize=None)
            def beta(j, x):
                if j == 0:
                    return special.get(x)
                rows = [r for r in range(3) if col[r] == j]
                counts = {}
                for ws in itertools.product(range(n), repeat=len(rows)):
                    sub = beta(j - 1, x + sum(SIGN[r] * w for r, w in zip(rows, ws)))
                    if j == 1 and sub is None:
                        continue
                    counts[sub] = min(2, counts.get(sub, 0) + 1)
                return frozenset(counts.items())
            for j in range(0, 5):
                plus = sum(1 for r in range(3) if 1 <= col[r] <= j and SIGN[r] > 0)
                minus = sum(1 for r in range(3) if 1 <= col[r] <= j and SIGN[r] < 0)
                Dmax, Dmin = (n - 1) * plus, -(n - 1) * minus
                lo_set = [x for x in range(-4 * n - 8, 4 * n + 9) if x + Dmax <= -2]
                hi_set = [x for x in range(-4 * n - 8, 4 * n + 9) if x + Dmin >= n + 1]
                vlo = {beta(j, x) for x in lo_set}
                vhi = {beta(j, x) for x in hi_set}
                total += 1
                if len(vlo) != 1 or len(vhi) != 1:
                    viol += 1
                    print("VIOLATION", n, col, j)
                # sharpness: the first x outside each set has another value
                if beta(j, -2 - Dmax + 1) != next(iter(vlo)):
                    sharp_lo += 1
                if beta(j, n + 1 - Dmin - 1) != next(iter(vhi)):
                    sharp_hi += 1
                if j == 1 and vlo == {frozenset()} and vhi == {frozenset()}:
                    zero_level1 += 1
                # the weaker statement of the note
                assert len({beta(j, x) for x in range(-4 * n - 8, -2 * n + 1)}) == 1
                assert len({beta(j, x) for x in range(2 * n, 4 * n + 9)}) == 1
    print(f"A. bases 2..7, 125 patterns, j = 0..4: {total} (base, pattern, j) cases; violations of the induction claim: {viol}")
    print(f"   value changes immediately outside the lower set in {sharp_lo} cases, outside the upper set in {sharp_hi} cases (of {total})")
    print(f"   j = 1: value on both sets is the zero function in {zero_level1} of {6 * 125} cases")

def run_B():
    from bookworm import fast as F
    from fractions import Fraction
    worst_end = worst_num = Fraction(0)
    cases = 0
    for n in list(range(2, 13)) + [61, 10 ** 6, 10 ** 18, 2 ** 1024 + 643, 2 ** 2000 + 1]:
        for col in itertools.product(range(0, 7), repeat=3):
            pieces = F.base_pieces(n)
            for level in range(1, 7):
                rows = [r for r in range(3) if col[r] == level]
                pos = sum(1 for r in rows if SIGN[r] > 0)
                dlo, dhi = -(n - 1) * (len(rows) - pos), (n - 1) * pos
                # numbers formed from the (merged) pieces one level down
                for lo, hi, val in pieces:
                    if level == 1 and val is None:
                        continue
                    nums = []
                    if lo is not None:
                        nums += [lo - dhi, lo - dhi + 1]
                    if hi is not None:
                        nums += [hi - dlo, hi - dlo + 1]
                    for v in nums:
                        assert -4 * n <= v <= 4 * n, (n, col, level, v)
                        worst_num = max(worst_num, Fraction(abs(v), n))
                pieces = F.lift(pieces, dlo, dhi, len(rows), level)
                cases += 1
                for lo, hi, val in pieces:
                    for v in (lo, hi):
                        if v is not None:
                            assert -2 * n <= v <= 2 * n, (n, col, level, v)
                            worst_end = max(worst_end, Fraction(abs(v), n))
                # merged: no two neighbours with equal value
                assert all(pieces[i][2] != pieces[i + 1][2] for i in range(len(pieces) - 1))
    print(f"B. program (lift), 16 bases up to 2^2000 + 1, 343 patterns, levels 1..6: {cases} lifts; "
          f"all end points in [-2n, 2n] (largest |end|/n = {float(worst_end):.3f}); all numbers formed in [-4n, 4n] (largest |number|/n = {float(worst_num):.3f})")

run_A()
run_B()
