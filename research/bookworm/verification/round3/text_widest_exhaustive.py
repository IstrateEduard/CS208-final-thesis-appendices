"""Round 3, lens "text": Section 8 says "in the runs of Section 9 the sets R_i had at most 35
elements" (outside Part 5).  exhaustive_small.py does not record the size.  This replays its
families with solve_fast and records the largest set and the largest number of pieces.
usage: python3 -B text_widest_exhaustive.py
"""
import os, sys, itertools
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))))
sys.path.insert(0, ROOT)
from bookworm.restoration import make, D, B
from bookworm.fast import solve_fast
families = [(2, 1, (1, 2, 3, 4), None), (3, 1, (1, 2, 3), None), (2, 2, (1, 2, 3), None),
            (4, 1, (1, 2, 3), None), (5, 1, (1, 2, 3), None), (8, 1, (1, 2, 3), (0, 1, 7))]
total = 0
best = bestp = 0
for base, m, levels, digits in families:
    for k in levels:
        cell_opts = [D(v) for v in (digits if digits is not None else range(base))] + [B(j) for j in range(1, k + 1)]
        top_opts = [D(0), D(1)] + [B(j) for j in range(1, k + 1)]
        w = p = n = 0
        for cols in itertools.product(itertools.product(cell_opts, repeat=3), repeat=m):
            for top in top_opts:
                st = {}
                solve_fast(make(base, cols, top), k, st)
                w = max(w, st["widest_reachable_set"]); p = max(p, st["max_pieces"]); n += 1
        total += n; best = max(best, w); bestp = max(bestp, p)
        print(f"base {base}, {m} column(s), level {k}: {n} instances, largest state set {w}, most pieces {p}", flush=True)
print(f"total {total} instances; largest state set {best}; most pieces {bestp}")
