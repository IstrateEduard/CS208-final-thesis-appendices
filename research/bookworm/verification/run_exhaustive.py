"""Exhaustive comparison: definition (two independent brute forces) vs my implementation
of the note's Section 4 algorithm, on EVERY instance of small families.

usage: python3 run_exhaustive.py <family> [<family> ...]
A family is  base:columns:level , e.g. 2:2:3 .  Every cell (including the top cell of
the boundary column) ranges over all written digits 0..base-1 and blanks of levels 1..level.
Options appended to the family:  ":noa1" skips the literal enumeration (a1) and keeps
only the solution-set evaluator (a2).
"""
import sys
import time
from itertools import product
from ref_impl import (bf_literal, bf_grouping, Tower, valid_carry, valid_integer,
                      count_solutions_dp, count_solutions_bruteforce, printed_level2, show)


def family(n, m, k):
    opts = list(range(n)) + [-j for j in range(1, k + 1)]
    for cells in product(opts, repeat=3 * m + 1):
        cols = [tuple(cells[3 * i:3 * i + 3]) for i in range(m)]
        yield cols + [(0, 0, cells[3 * m])]


def main():
    grand = 0
    grand_bad = 0
    for fam in sys.argv[1:]:
        parts = fam.split(":")
        n, m, k = int(parts[0]), int(parts[1]), int(parts[2])
        use_a1 = "noa1" not in parts[3:]
        t0 = time.time()
        tot = yes = 0
        bad_a1a2 = bad_tower = bad_valid = bad_uniq = 0
        pr_tot = pr_wrong_yes = pr_wrong_no = 0          # printed algorithm, paper's model
        pr01_tot = 0
        examples = []
        for allcols in family(n, m, k):
            tot += 1
            a2 = bf_grouping(n, allcols, k)
            tw = Tower(n, allcols, k)
            b = tw.decide()
            if use_a1:
                a1 = bf_literal(n, allcols, k)
                if a1 != a2:
                    bad_a1a2 += 1
                    if len(examples) < 5:
                        examples.append(("a1!=a2", show(n, allcols), a1, a2))
                # the two validity notions (integer arithmetic vs the paper's carry rule)
                a1c = bf_literal(n, allcols, k, validity=valid_carry)
                if a1c != a1:
                    bad_valid += 1
                    if len(examples) < 5:
                        examples.append(("integer!=carry", show(n, allcols), a1, a1c))
            if b != a2:
                bad_tower += 1
                if len(examples) < 5:
                    examples.append(("tower!=definition", show(n, allcols), b, a2))
            # Theorem B: uniqueness test against the exact number of solutions
            u = tw.unique_solution()
            cnt = count_solutions_dp(n, allcols)
            if use_a1 and cnt != count_solutions_bruteforce(n, allcols):
                bad_uniq += 1
            if u != (cnt == 1):
                bad_uniq += 1
                if len(examples) < 5:
                    examples.append(("unique!=count", show(n, allcols), u, cnt))
            yes += a2
            # the printed level-2 algorithm on instances inside the paper's model:
            # top cell a written 0 or 1
            if k == 2 and allcols[-1][2] in (0, 1):
                pr01_tot += 1
                p = printed_level2(n, allcols)
                if p and not a2:
                    pr_wrong_yes += 1
                if a2 and not p:
                    pr_wrong_no += 1
        line = ("base %d, %d column(s), level %d: %d instances (%d yes); "
                "a1-vs-a2 mismatches: %s; integer-vs-carry validity mismatches: %s; "
                "tower-vs-definition mismatches: %d; uniqueness-test mismatches: %d"
                % (n, m, k, tot, yes,
                   bad_a1a2 if use_a1 else "n/a", bad_valid if use_a1 else "n/a",
                   bad_tower, bad_uniq))
        if k == 2:
            line += ("; printed Sec.6.2 algorithm on the %d instances with top cell a written 0/1: "
                     "wrong yes %d, wrong no %d" % (pr01_tot, pr_wrong_yes, pr_wrong_no))
        line += "; %.0fs" % (time.time() - t0)
        print(line, flush=True)
        for e in examples:
            print("   EXAMPLE", e, flush=True)
        grand += tot
        grand_bad += bad_tower + bad_uniq + (bad_a1a2 + bad_valid if use_a1 else 0)
    print("TOTAL instances %d, total mismatches %d" % (grand, grand_bad), flush=True)


if __name__ == "__main__":
    main()
