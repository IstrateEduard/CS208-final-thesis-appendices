"""Experiment 3: how the running time of the tower algorithm grows with the number of columns.

Instances are correct base-10 additions with m columns in which some cells have been erased
into blanks of random levels (base 4 for level 4).  Two erasure rates are used: "dense"
erases about half of the cells (the answer is then almost always no), "sparse" erases about
one cell in m (so that yes-instances occur at every size).
Reports the time, the number of automaton steps computed, and the largest set of states
that the top level ever has to keep.  A polynomial-time algorithm for fixed k should show
time growing in proportion to m and a state set that stops growing.

usage: python3 bookworm/experiments/scaling.py
"""
import os, sys, random, time
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
from bookworm.restoration import make, D, B, decide

rng = random.Random(2026)


def random_instance(k, base, m, p_digit):
    """A correct addition of two random m-digit numbers in which each cell is kept with
    probability p_digit and otherwise becomes a blank of a random level."""
    a = [rng.randrange(base) for _ in range(m)]
    b = [rng.randrange(base) for _ in range(m)]
    cols, carry = [], 0
    for i in range(m):
        total = a[i] + b[i] + carry
        digits = (a[i], b[i], total % base)
        carry = total // base
        cols.append(tuple(D(v) if rng.random() < p_digit else B(rng.randint(1, k)) for v in digits))
    return make(base, cols, D(carry))


for k, base, sizes, reps in ((2, 10, (50, 100, 200, 400, 800, 1600), 6), (3, 10, (25, 50, 100, 200, 400), 6), (4, 4, (10, 20, 40, 80), 6)):
    for label in ("dense", "sparse"):
        for m in sizes:
            p_digit = 0.5 if label == "dense" else 1 - 1.0 / (3 * m) * 3
            tt = steps = widest = yes = 0
            for _ in range(reps):
                inst = random_instance(k, base, m, p_digit)
                st = {}
                t = time.time()
                ans = decide(inst, k, st)
                tt += time.time() - t
                steps += st["steps"]
                widest = max(widest, st["widest_reachable_set"])
                yes += ans
            print(f"level {k}, base {base}, {label:6s} blanks, {m:5d} columns: {tt/reps:8.3f} s per instance, "
                  f"{steps//reps:9d} automaton steps, largest state set kept: {widest:4d}, yes-answers: {yes}/{reps}", flush=True)
