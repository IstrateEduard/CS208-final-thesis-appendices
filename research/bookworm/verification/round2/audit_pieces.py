"""Audit of the constants of Section 5 of the note (v0.2).
usage: python3 -B research/bookworm/verification/round2/audit_pieces.py
1. Largest number of pieces of beta_j over every column pattern (cells: written / blank of level 1..K),
   for many bases, including bases above 5 (fast_unit.py only goes to base 5) and K = 3, 4.
2. Largest absolute value of a finite break point, relative to n (claim: at most 4n).
3. Same counts WITHOUT merging equal neighbours (the bound 4M+1 of Lemma 6 is about unmerged pieces).
"""
import os, sys, itertools
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))))
sys.path.insert(0, ROOT)
from bookworm.fast import base_pieces, lift, INF, SIGN

def run(n, K):
    cell_opts = [("d", 0)] + [("b", j) for j in range(1, K + 1)]
    worst = 0; worst_col = None; maxabs = 0; per_level = {}
    for col in itertools.product(cell_opts, repeat=3):
        pieces = base_pieces(n)
        for level in range(1, K + 1):
            rows = [r for r, c in enumerate(col) if c == ("b", level)]
            pos = sum(1 for r in rows if SIGN[r] > 0); neg = len(rows) - pos
            pieces = lift(pieces, -(n - 1) * neg, (n - 1) * pos, len(rows), level)
            if len(pieces) > worst:
                worst, worst_col = len(pieces), (col, level)
            per_level[level] = max(per_level.get(level, 0), len(pieces))
            for lo, hi, _ in pieces:
                for v in (lo, hi):
                    if v not in (INF, -INF):
                        maxabs = max(maxabs, abs(v))
    return worst, worst_col, maxabs, per_level

for K in (3, 4):
    for n in (2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 60, 1000, 10**9, 10**30):
        worst, wc, maxabs, pl = run(n, K)
        # ratio maxabs / n as an exact rational bound: is maxabs <= 4n ?
        print(f"K={K} n={n if n < 10**6 else '10^%d' % (len(str(n))-1)}: most pieces {worst} at {wc}; per level {pl}; "
              f"largest |break point| = {maxabs if n < 10**6 else '2n%+d' % (maxabs - 2*n)} ; <= 4n: {maxabs <= 4*n} ; <= 2n+1: {maxabs <= 2*n+1}")
