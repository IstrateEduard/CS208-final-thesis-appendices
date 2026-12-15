"""Experiment 2: EVERY small instance, not a random sample.

Families (every cell a written digit or a blank of level 1..k; the top cell of the sum is a
written 0, a written 1, or a blank of any level):
    base 2, one and two columns, k = 1, 2, 3;      base 2, one column, k = 4;
    base 3, one column, k = 1, 2, 3;               base 3, two columns, k = 1, 2;
    base 4 and base 5, one column, k = 1, 2, 3;
    base 8, one column, k = 1, 2, 3, written digits restricted to 0, 1 and 7.
(Base 3 with two columns was added on the advice of a reviewer: with one column a carry of 1
never enters a column that has blanks, and in base 2 the four special values of e are
adjacent, so some faults in the interval code went unnoticed.)
Both algorithms of the note (solve: tries all digits; solve_fast: never enumerates digits)
are compared with the definition on each instance, and for every yes-answer the filling each
of them returns is checked: it must give a digit of the base to exactly the level-k blanks,
and it must satisfy the definition.  For level 2, on the instances whose top
cell is a written digit, the two published algorithms are run as well.

usage: python3 bookworm/experiments/exhaustive_small.py
"""
import os, sys, itertools, time
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
from bookworm.restoration import (make, D, B, brute_force, brute_exactly_one, is_valid, filling_fits, solve,
                                  printed_level2, thesis_level2)
from bookworm.fast import solve_fast

t0 = time.time()
grand_bad = 0
grand_total = 0
grand_fillings = 0
families = [(2, 1, (1, 2, 3, 4), None), (3, 1, (1, 2, 3), None), (2, 2, (1, 2, 3), None),
            (3, 2, (1, 2), None),
            (4, 1, (1, 2, 3), None), (5, 1, (1, 2, 3), None), (8, 1, (1, 2, 3), (0, 1, 7))]
for base, m, levels, digits in families:
    for k in levels:
        cell_opts = [D(v) for v in (digits if digits is not None else range(base))] + [B(j) for j in range(1, k + 1)]
        top_opts = [D(0), D(1)] + [B(j) for j in range(1, k + 1)]
        col_opts = list(itertools.product(cell_opts, repeat=3))
        tot = yes = bad = bad_fast = model = pr_yes = pr_no = th_yes = th_no = fillings = bad_fill = 0
        for cols in itertools.product(col_opts, repeat=m):
            for top in top_opts:
                inst = make(base, cols, top)
                truth = brute_force(inst, k)
                tot += 1
                yes += truth
                got, w = solve(inst, k)
                got_fast, w_fast = solve_fast(inst, k)
                if got != truth:
                    bad += 1
                    print("MISMATCH solve", k, inst, flush=True)
                if got_fast != truth:
                    bad_fast += 1
                    print("MISMATCH solve_fast", k, inst, flush=True)
                for name, answer, filling in (("solve", got, w), ("solve_fast", got_fast, w_fast)):
                    if answer:
                        fillings += 1
                        good = filling_fits(inst, filling, k) and (is_valid(inst, filling) if k == 1
                                                                 else brute_exactly_one(inst, k - 1, filling))
                        if not good:
                            bad_fill += 1
                            print("MISMATCH filling of", name, k, inst, filling, flush=True)
                    elif filling is not None:
                        bad_fill += 1
                        print("MISMATCH filling returned with a no-answer by", name, k, inst, flush=True)
                if k == 2 and top[0] == "d":
                    model += 1
                    p, t = printed_level2(inst), thesis_level2(inst)
                    pr_yes += (p and not truth); pr_no += (truth and not p)
                    th_yes += (t and not truth); th_no += (truth and not t)
        note = "" if digits is None else f" (written digits {digits})"
        print(f"base {base}, {m} column(s), level {k}{note}: all {tot} instances ({yes} yes); mismatches with the definition: "
              f"solve {bad}, solve_fast {bad_fast}; returned fillings checked: {fillings}, wrong: {bad_fill}", flush=True)
        if k == 2:
            print(f"         of these, {model} have a written 0 or 1 as top cell; algorithm printed in the FUN paper: "
                  f"{pr_yes} wrong yes, {pr_no} wrong no; algorithm of the 2025 thesis (literal reading, paper's model): "
                  f"{th_yes} wrong yes, {th_no} wrong no", flush=True)
        grand_bad += bad + bad_fast + bad_fill
        grand_total += tot
        grand_fillings += fillings
print(f"instances: {grand_total}   returned fillings checked: {grand_fillings}   "
      f"total mismatches of the two algorithms of the note: {grand_bad}   time: {time.time()-t0:.0f}s")
