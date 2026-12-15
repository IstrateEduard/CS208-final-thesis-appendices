"""Experiment 6: how large do the sets R_i get when EVERY column has a blank of the top level?

The bound of the note for the number of states kept per column, |Q_{k-1}|, is astronomically
large from k = 4 on.  The other experiments use instances on which the sets stay small.  This
one uses the family that a round-3 referee found to be hard for the program (their runs:
research/bookworm/verification/round3/code_logs/code_perf4_k4.log and code_perf4_k5.log):

    a correct addition in the given base with m columns; in every column one cell, at a random
    position, becomes a blank of level k, and each other cell becomes a blank of a random level
    1..k with probability 1/2.

For each size three instances are solved with the algorithm of Section 5 (solve_fast); printed
are the largest set R_i and the time.  A size is not run if the size before it took more than
LIMIT seconds for one instance.

usage: python3 bookworm/experiments/state_growth.py [LIMIT = 20]
"""
import os, sys, random, time
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
from bookworm.restoration import make, D, B
from bookworm.fast import solve_fast

LIMIT = float(sys.argv[1]) if len(sys.argv) > 1 else 20.0
sys.setrecursionlimit(10000)


def instance(rng, base, m, k):
    cols, carry = [], 0
    for _ in range(m):
        a, b = rng.randrange(base), rng.randrange(base)
        total = a + b + carry
        cells = [D(a), D(b), D(total % base)]
        carry = total // base
        forced = rng.randrange(3)
        for r in range(3):
            if r == forced:
                cells[r] = B(k)
            elif rng.random() < 0.5:
                cells[r] = B(rng.randint(1, k))
        cols.append(tuple(cells))
    return make(base, cols, D(carry))


rng = random.Random(2026)
for base_name, base in (("10", 10), ("10^18", 10 ** 18)):
    for k in (2, 3, 4, 5):
        m = 125
        while m <= 4000:
            sizes, times, answers = [], [], []
            for _ in range(3):
                inst = instance(rng, base, m, k)
                stats = {}
                t = time.perf_counter()
                answer, _filling = solve_fast(inst, k, stats)
                times.append(time.perf_counter() - t)
                sizes.append(stats["widest_reachable_set"])
                answers.append(answer)
            sizes.sort()
            print(f"base {base_name:5s} level {k}, {m:5d} columns: largest set R_i in three instances "
                  f"{sizes[0]:6d} {sizes[1]:6d} {sizes[2]:6d};  slowest instance {max(times):7.2f} s "
                  f"= {1e6 * max(times) / m:8.0f} microseconds per column;  yes-answers {sum(answers)}/3", flush=True)
            if max(times) > LIMIT:
                print(f"base {base_name:5s} level {k}: larger sizes not run (one instance took more than {LIMIT:.0f} s)", flush=True)
                break
            m *= 2
