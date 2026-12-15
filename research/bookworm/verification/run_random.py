"""Random comparison: definition (a1 literal when affordable, a2 solution-set always)
against my implementation of the note's Section 4 algorithm (b), plus the witness check,
the uniqueness test (Theorem B) and the printed level-2 algorithm (c).

usage: python3 run_random.py <seed> <instances per level> <mode> [levels]
mode: cells | planted | planted_cover | planted_edge | cells_edge | cells_long | planted_long
"""
import sys
import time
import random
from ref_impl import (bf_literal, bf_grouping, Tower, count_solutions_dp, printed_level2, show)
from gen import gen_random_cells, gen_planted, n_blanks

SOL_LIMIT = 20000        # instances with more solutions than this are redrawn
A1_LIMIT = 3000          # the literal enumeration is run when base^(number of blanks) <= this


def draw(rng, k, mode):
    if mode == "cells":
        return gen_random_cells(rng, k)
    if mode == "cells_edge":
        n = rng.randint(2, 10)
        return gen_random_cells(rng, k, n=n, digits=sorted(set([0, 1 % n, (n - 2) % n, n - 1])))
    if mode == "planted":
        return gen_planted(rng, k)
    if mode == "planted_cover":
        return gen_planted(rng, k, cover=True)
    if mode == "planted_edge":
        return gen_planted(rng, k, cover=True, edge_digits=True)
    if mode == "cells_long":          # 5 to 12 columns, fewer blanks per column
        return gen_random_cells(rng, k, m=rng.randint(5, 12), p_blank=rng.choice([0.1, 0.2, 0.3]))
    if mode == "planted_long":
        return gen_planted(rng, k, m=rng.randint(5, 12), p_blank=rng.choice([0.1, 0.2, 0.3, 0.4]),
                           cover=True, edge_digits=rng.random() < 0.5)
    raise ValueError(mode)


def substitute(allcols, V):
    out = [list(col) for col in allcols]
    for (i, r), v in V.items():
        out[i][r] = v
    return [tuple(col) for col in out]


def main():
    seed = int(sys.argv[1])
    per_level = int(sys.argv[2])
    mode = sys.argv[3]
    levels = [int(x) for x in sys.argv[4].split(",")] if len(sys.argv) > 4 else [1, 2, 3, 4]
    rng = random.Random(seed)
    grand_bad = 0
    grand = 0
    for k in levels:
        t0 = time.time()
        tot = yes = redrawn = 0
        n_a1 = bad_a1 = bad_tower = bad_wit = n_wit = bad_uniq = 0
        pr_tot = pr_wy = pr_wn = 0
        bases = {}
        maxR = 0
        examples = []
        while tot < per_level:
            n, allcols = draw(rng, k, mode)
            cnt = count_solutions_dp(n, allcols)
            if cnt > SOL_LIMIT:
                redrawn += 1
                continue
            tot += 1
            bases[n] = bases.get(n, 0) + 1
            a2 = bf_grouping(n, allcols, k)
            if n ** n_blanks(allcols) <= A1_LIMIT:
                n_a1 += 1
                a1 = bf_literal(n, allcols, k)
                if a1 != a2:
                    bad_a1 += 1
                    if len(examples) < 5:
                        examples.append(("a1!=a2", n, allcols, a1, a2))
            tw = Tower(n, allcols, k)
            if k >= 2:
                b, V = tw.decide(witness=True)
            else:
                b, V = tw.decide(), None
            maxR = max(maxR, tw.max_R)
            if b != a2:
                bad_tower += 1
                if len(examples) < 5:
                    examples.append(("tower!=definition", n, allcols, b, a2))
            if b and k >= 2:
                # the returned filling of the level-k blanks must make
                # EX! v_{k-1} ... EX! v_1 : valid  true (checked by the definition)
                n_wit += 1
                red = substitute(allcols, V)
                if not bf_grouping(n, red, k):
                    bad_wit += 1
                    if len(examples) < 5:
                        examples.append(("bad witness", n, allcols, V))
            if tw.unique_solution() != (cnt == 1):
                bad_uniq += 1
                if len(examples) < 5:
                    examples.append(("unique!=count", n, allcols, cnt))
            yes += a2
            if k == 2 and allcols[-1][2] in (0, 1):
                pr_tot += 1
                p = printed_level2(n, allcols)
                if p and not a2:
                    pr_wy += 1
                if a2 and not p:
                    pr_wn += 1
        line = ("mode %s, level %d: %d instances (%d yes, %d no; %d redrawn for >%d solutions); "
                "literal enumeration run on %d, a1-vs-a2 mismatches %d; tower-vs-definition mismatches %d; "
                "witnesses checked %d, wrong %d; uniqueness-test mismatches %d; largest R_i %d"
                % (mode, k, tot, yes, tot - yes, redrawn, SOL_LIMIT, n_a1, bad_a1, bad_tower,
                   n_wit, bad_wit, bad_uniq, maxR))
        if k == 2:
            line += ("; printed Sec.6.2 algorithm on %d instances with top a written 0/1: "
                     "wrong yes %d, wrong no %d" % (pr_tot, pr_wy, pr_wn))
        line += "; bases " + ",".join("%d:%d" % (b_, bases[b_]) for b_ in sorted(bases))
        line += "; %.0fs" % (time.time() - t0)
        print(line, flush=True)
        for e in examples:
            print("   EXAMPLE", e[0], show(e[1], e[2]), e[3:], flush=True)
        grand += tot
        grand_bad += bad_a1 + bad_tower + bad_wit + bad_uniq
    print("TOTAL instances %d, total mismatches %d (seed %d, mode %s)" % (grand, grand_bad, seed, mode), flush=True)


if __name__ == "__main__":
    main()
