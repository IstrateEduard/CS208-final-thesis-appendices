"""Cross-check the compiled solver (tiles/bruteforce.cpp) against the Python brute force.

Random small instances, all four prune levels of the compiled solver.  Every "solvable"
answer is replayed by the referee.

usage: python3 tiles/experiments/cbrute_crosscheck.py [instances=1200] [seed=5]
"""
import os, sys, random, time
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
from tiles.game import Instance, simulate, solve
from tiles.cbrute import solve_c

N = int(sys.argv[1]) if len(sys.argv) > 1 else 1200
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 5)
t0 = time.time()
dis = yes = 0
for it in range(N):
    n = rng.randint(3, 8)
    k = rng.randint(2, 9)
    tiles = [set() for _ in range(n)]
    for f in range(k):
        d = rng.choice([2, 2, 2, 4, 4, 4, 6]) if n >= 6 else rng.choice([2, 2, 4, 4]) if n >= 4 else 2
        for i in rng.sample(range(n), d):
            tiles[i].add(f)
    inst = Instance(tiles)
    ref = solve(inst) is not None
    yes += ref
    for lvl in (0, 1, 2, 3):
        ans, walk, info = solve_c(inst, 20, 16, lvl)
        if ans is True:
            ok, msg = simulate(inst, walk)
            assert ok, (msg, tiles)
        if ans != ref:
            dis += 1
            print("DISAGREE", lvl, ans, ref, [sorted(t) for t in tiles], flush=True)
print(f"compiled solver vs Python brute force: {N} random instances x 4 prune levels, "
      f"solvable: {yes}, unsolvable: {N-yes}, disagreements: {dis}, time: {time.time()-t0:.0f}s")
