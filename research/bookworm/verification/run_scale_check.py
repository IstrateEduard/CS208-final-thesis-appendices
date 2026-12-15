"""Correctness on LONG instances (the note's Section 7 says these were 'only timed, not
verified').  The solution-set evaluator (a2) does not enumerate n^(number of blanks)
assignments, only the valid fillings, so it can evaluate the definition on instances with
50 to 400 columns as long as they have at most 20,000 solutions.

Compared: the definition (a2), my implementation of Section 4, and the project's
bookworm.restoration.decide / solve (witness checked by the definition).

usage: python3 -B run_scale_check.py <seed> <instances>
"""
import os
import sys
import time
import random

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
sys.path.insert(0, ROOT)
from bookworm import restoration as R                                   # noqa: E402
from ref_impl import bf_grouping, Tower, count_solutions_dp, show       # noqa: E402


def to_project(n, allcols):
    def cell(x):
        return R.D(x) if x >= 0 else R.B(-x)
    return R.make(n, [tuple(cell(x) for x in col) for col in allcols[:-1]], cell(allcols[-1][2]))


def substitute(allcols, V):
    out = [list(col) for col in allcols]
    for (i, r), v in V.items():
        out[i][r] = v
    return [tuple(col) for col in out]


def gen(rng, k, n, m, nblank, clustered):
    """a correct addition with `nblank` cells erased; clustered=True puts the erased cells
    in a few neighbouring columns (so that carries interact), otherwise anywhere"""
    a = [rng.randrange(n) for _ in range(m)]
    b = [rng.randrange(n) for _ in range(m)]
    c = 0
    full = []
    for i in range(m):
        tot = a[i] + b[i] + c
        full.append([a[i], b[i], tot % n])
        c = tot // n
    full.append([0, 0, c])
    if clustered:
        start = rng.randrange(0, max(1, m - 6))
        cells = [(i, r) for i in range(start, min(m, start + 6)) for r in range(3)]
    else:
        cells = [(i, r) for i in range(m) for r in range(3)] + [(m, 2)]
    for (i, r) in rng.sample(cells, min(nblank, len(cells))):
        full[i][r] = -rng.randint(1, k)
    return [tuple(col) for col in full]


def main():
    seed, N = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(seed)
    t0 = time.time()
    tot = yes = bad_mine = bad_theirs = bad_wit = redraw = 0
    by_m = {}
    by_k = {}
    examples = []
    while tot < N:
        k = rng.randint(1, 4)
        n = rng.choice([2, 3, 4, 5, 7, 10])
        m = rng.choice([50, 100, 200, 400])
        allcols = gen(rng, k, n, m, rng.randint(3, 16), rng.random() < 0.5)
        if count_solutions_dp(n, allcols) > 20000:
            redraw += 1
            continue
        tot += 1
        by_m[m] = by_m.get(m, 0) + 1
        by_k[k] = by_k.get(k, 0) + 1
        truth = bf_grouping(n, allcols, k)
        yes += truth
        if Tower(n, allcols, k).decide() != truth:
            bad_mine += 1
            if len(examples) < 3:
                examples.append(("mine", k, show(n, allcols)))
        ans, wit = R.solve(to_project(n, allcols), k)
        if ans != truth:
            bad_theirs += 1
            if len(examples) < 3:
                examples.append(("theirs", k, show(n, allcols)))
        if ans and k >= 2 and not bf_grouping(n, substitute(allcols, wit), k):
            bad_wit += 1
    print("long instances: %d (%d yes, %d no; %d redrawn for >20000 solutions); columns %s; levels %s; "
          "definition vs my Section-4 implementation: %d mismatches; definition vs bookworm.restoration.solve: "
          "%d mismatches; wrong witnesses: %d; %.0fs (seed %d)"
          % (tot, yes, tot - yes, redraw, dict(sorted(by_m.items())), dict(sorted(by_k.items())),
             bad_mine, bad_theirs, bad_wit, time.time() - t0, seed), flush=True)
    for e in examples:
        print("   EXAMPLE", e)


if __name__ == "__main__":
    main()
