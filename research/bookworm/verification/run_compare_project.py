"""Final step of the review: the project's code (bookworm/restoration.py) against my own
implementation (ref_impl.py), on random instances.  Run only after ref_impl.py was
finished and tested.

Compared, instance by instance:
  restoration.brute_force      vs  my bf_grouping (and bf_literal when small)
  restoration.decide           vs  my Tower.decide
  restoration.solve            ->  the returned filling is checked by MY definition evaluator
  restoration.printed_level2   vs  my printed_level2           (level-2 instances)
  restoration.has_unique_solution / count_solutions  vs  my exact count  (level-1 instances)
  restoration.parse            vs  restoration.make on the same puzzle written as strings

usage: python3 -B run_compare_project.py <seed> <instances per level and mode> [levels, e.g. 5,6]
"""
import os
import sys
import time
import random

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
sys.path.insert(0, ROOT)
from bookworm import restoration as R          # noqa: E402
from ref_impl import (bf_literal, bf_grouping, Tower, count_solutions_dp, printed_level2,   # noqa: E402
                      valid_integer, show)
from gen import gen_random_cells, gen_planted, n_blanks                                    # noqa: E402


def to_project(n, allcols):
    def cell(x):
        return R.D(x) if x >= 0 else R.B(-x)
    cols = [tuple(cell(x) for x in col) for col in allcols[:-1]]
    return R.make(n, cols, cell(allcols[-1][2]))


def to_strings(n, allcols):
    """most significant digit first; '_' level 1, 'A' level 2, 'B' level 3, 'C' level 4"""
    def ch(x):
        if x >= 0:
            return str(x)
        return "_" if x == -1 else chr(ord("A") + (-x) - 2)
    body = allcols[:-1]
    a = "".join(ch(col[0]) for col in reversed(body))
    b = "".join(ch(col[1]) for col in reversed(body))
    s = ch(allcols[-1][2]) + "".join(ch(col[2]) for col in reversed(body))
    return a, b, s


def substitute(allcols, V):
    out = [list(col) for col in allcols]
    for (i, r), v in V.items():
        out[i][r] = v
    return [tuple(col) for col in out]


def main():
    seed = int(sys.argv[1])
    N = int(sys.argv[2])
    levels = [int(x) for x in sys.argv[3].split(",")] if len(sys.argv) > 3 else [1, 2, 3, 4]
    rng = random.Random(seed)
    grand = 0
    grand_bad = 0
    disagreements = []
    for mode in ("cells", "planted"):
        for k in levels:
            t0 = time.time()
            tot = yes = 0
            bad = dict(brute=0, decide=0, witness=0, printed=0, unique=0, count=0, parse=0, mine=0)
            n_wit = n_printed = n_printed01 = n_unique = n_parse = 0
            while tot < N:
                if mode == "cells":
                    n, allcols = gen_random_cells(rng, k)
                else:
                    n, allcols = gen_planted(rng, k, cover=rng.random() < 0.5)
                cnt = count_solutions_dp(n, allcols)
                if cnt > 20000 or n ** n_blanks(allcols) > 60000:
                    continue
                tot += 1
                inst = to_project(n, allcols)
                mine_def = bf_grouping(n, allcols, k)
                mine_alg = Tower(n, allcols, k).decide()
                if mine_def != mine_alg:
                    bad["mine"] += 1
                    disagreements.append(("my definition vs my algorithm", k, show(n, allcols), mine_def, mine_alg))
                their_def = R.brute_force(inst, k)
                their_alg, wit = R.solve(inst, k)
                if R.decide(inst, k) != their_alg:
                    bad["decide"] += 1
                    disagreements.append(("their decide vs their solve", k, show(n, allcols)))
                if their_def != mine_def:
                    bad["brute"] += 1
                    disagreements.append(("their brute_force vs my definition", k, show(n, allcols), their_def, mine_def))
                if their_alg != mine_def:
                    bad["decide"] += 1
                    disagreements.append(("their decide vs my definition", k, show(n, allcols), their_alg, mine_def))
                if their_alg:
                    n_wit += 1
                    red = substitute(allcols, wit)
                    if k == 1:
                        ok = all(x >= 0 for col in red for x in col) and valid_integer(n, red)
                    else:
                        # only level-k blanks may be filled by the witness, and all of them
                        ok = (all(x != -k for col in red for x in col)
                              and set(wit) == {(i, r) for i, col in enumerate(allcols) for r, x in enumerate(col) if x == -k}
                              and bf_grouping(n, red, k))
                    if not ok:
                        bad["witness"] += 1
                        disagreements.append(("their witness fails my definition", k, show(n, allcols), wit))
                yes += mine_def
                if k == 2:
                    n_printed += 1
                    if allcols[-1][2] in (0, 1):
                        n_printed01 += 1
                    if R.printed_level2(inst) != printed_level2(n, allcols):
                        bad["printed"] += 1
                        disagreements.append(("printed_level2 differs", k, show(n, allcols)))
                if k == 1:
                    n_unique += 1
                    if R.count_solutions(inst) != cnt:
                        bad["count"] += 1
                        disagreements.append(("count_solutions differs", k, show(n, allcols), R.count_solutions(inst), cnt))
                    if R.has_unique_solution(inst) != (cnt == 1):
                        bad["unique"] += 1
                        disagreements.append(("has_unique_solution differs", k, show(n, allcols)))
                if n <= 10:
                    n_parse += 1
                    a, b, s = to_strings(n, allcols)
                    if R.parse(n, a, b, s) != inst:
                        bad["parse"] += 1
                        disagreements.append(("parse differs from make", k, show(n, allcols), (a, b, s)))
            nbad = sum(bad.values())
            print("mode %s, level %d: %d instances (%d yes); disagreements: brute_force %d, decide %d, "
                  "witness (of %d) %d, printed_level2 (of %d, %d with top a written 0/1) %d, "
                  "has_unique_solution/count_solutions (of %d) %d/%d, parse (of %d) %d, "
                  "my own definition-vs-algorithm %d; %.0fs"
                  % (mode, k, tot, yes, bad["brute"], bad["decide"], n_wit, bad["witness"],
                     n_printed, n_printed01, bad["printed"], n_unique, bad["unique"], bad["count"],
                     n_parse, bad["parse"], bad["mine"], time.time() - t0), flush=True)
            grand += tot
            grand_bad += nbad
    print("TOTAL instances %d, total disagreements %d (seed %d)" % (grand, grand_bad, seed), flush=True)
    for d in disagreements[:50]:
        print("   DISAGREEMENT", d, flush=True)


if __name__ == "__main__":
    main()
