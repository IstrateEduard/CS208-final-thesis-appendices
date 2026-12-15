"""Round 3, lens "text": the sentence of Section 5.4 on the number of pieces, and the
end points, recomputed from the DEFINITION of beta_j (Section 5.2) by enumeration of digits.
No import from bookworm/.

For each base and each pattern of cells (0 = written, 1..4 = blank of that level) the
function beta_j is tabulated on a window wide enough to contain every change of value,
and its maximal intervals of constancy are counted.

usage: python3 -B text_pieces.py [max_base=12]
"""
import itertools, sys
from functools import lru_cache

SIGN = (1, 1, -1)
MAXB = int(sys.argv[1]) if len(sys.argv) > 1 else 12


def analyse(n, pattern, top_level):
    @lru_cache(maxsize=None)
    def beta(j, x):
        if j == 0:
            return {-1: (1, 0), 0: (0, 0), n - 1: (1, 1), n: (0, 1)}.get(x)
        rows = [r for r in range(3) if pattern[r] == j]
        counts = {}
        for ws in itertools.product(range(n), repeat=len(rows)):
            sub = beta(j - 1, x + sum(SIGN[r] * w for r, w in zip(rows, ws)))
            if j == 1 and sub is None:
                continue
            counts[sub] = min(2, counts.get(sub, 0) + 1)
        return frozenset(counts.items())

    W = 5 * n + 8                       # every change of value lies well inside [-W, W] (checked below)
    res = {}
    for j in range(0, top_level + 1):
        vals = [beta(j, x) for x in range(-W, W + 1)]
        changes = [x for x, (u, v) in zip(range(-W + 1, W + 1), zip(vals, vals[1:])) if u != v]
        # a change at x means: a piece ends at x-1 and a piece starts at x
        ends = [x - 1 for x in changes] + list(changes)
        assert not changes or (min(changes) > -W + n and max(changes) < W - n), "window too small"
        res[j] = (len(changes) + 1, max((abs(e) for e in ends), default=0))
    return res


for n in range(2, MAXB + 1):
    best = 0
    best_patterns = set()
    far = 0
    per_level = {}
    for pattern in itertools.product(range(0, 5), repeat=3):
        res = analyse(n, pattern, 4)
        for j, (cnt, e) in res.items():
            far = max(far, e)
            per_level[j] = max(per_level.get(j, 0), cnt)
            if cnt > best:
                best, best_patterns = cnt, {(pattern, j)}
            elif cnt == best:
                best_patterns.add((pattern, j))
    three_levels = all(len(set(p)) == 3 and 0 not in p for p, _ in best_patterns)
    print(f"base {n:2d}: largest number of pieces {best}; by level j=0..4: {[per_level[j] for j in range(5)]}; "
          f"largest |end point| {far} (2n = {2 * n}); maximum reached only by columns with three blanks of three "
          f"different levels: {three_levels}; number of (pattern, j) reaching it: {len(best_patterns)}", flush=True)
    if not three_levels:
        other = sorted(p for p in best_patterns if not (len(set(p[0])) == 3 and 0 not in p[0]))[:4]
        print(f"         other patterns reaching the maximum, e.g. {other}")
