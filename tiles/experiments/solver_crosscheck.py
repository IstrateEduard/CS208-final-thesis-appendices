"""Cross-check the exact solvers against each other on random small instances.

  solve        : brute force over game states (tiles/game.py)
  solve_plain  : same without any pruning
  solve_static : enumeration of partner structures (tiles/static_solver.py)
  solve_static_sat : the same formulation, solved with a SAT solver (tiles/static_sat.py)
  solve_sat    : time-expanded SAT encoding of the game itself (only on a subsample; slow)

usage: python3 tiles/experiments/solver_crosscheck.py [instances=4000] [seed=1]
"""
import os, sys, random, time
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
from tiles.game import Instance, simulate, solve, solve_plain
from tiles.static_solver import solve_static
from tiles.satsolver import solve_sat
from tiles.static_sat import solve_static_sat

N = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
t0 = time.time()
yes = dis = sat_checked = 0
by_share = {}
for it in range(N):
    n = rng.randint(3, 8)
    k = rng.randint(2, 9)
    tiles = [set() for _ in range(n)]
    for f in range(k):
        d = rng.choice([2, 2, 2, 4, 4, 4, 6]) if n >= 6 else rng.choice([2, 2, 4, 4]) if n >= 4 else 2
        for i in rng.sample(range(n), d):
            tiles[i].add(f)
    if rng.random() < 0.2:                       # sometimes duplicate a tile (multiset!)
        a, b = rng.sample(range(n), 2)
        tiles[b] = set(tiles[a])
        # restore even feature counts by toggling on one more tile
        cnt = {}
        for t in tiles:
            for f in t:
                cnt[f] = cnt.get(f, 0) + 1
        c = rng.choice([i for i in range(n) if i not in (a, b)])
        for f, m in cnt.items():
            if m % 2:
                tiles[c] ^= {f}
    inst = Instance(tiles)
    r = [solve(inst), solve_plain(inst), solve_static(inst), solve_static_sat(inst)]
    names = ["solve", "solve_plain", "solve_static", "solve_static_sat"]
    if it % 20 == 0 and inst.size() <= 40:
        r.append(solve_sat(inst)); names.append("solve_sat"); sat_checked += 1
    for w in r:
        if w is not None:
            ok, msg = simulate(inst, w)
            assert ok, ("a solver returned an illegal walk", tiles, w, msg)
    ans = [w is not None for w in r]
    if len(set(ans)) != 1:
        dis += 1
        print("DISAGREEMENT", dict(zip(names, ans)), [sorted(t) for t in tiles], flush=True)
    yes += ans[0]
    s = inst.sharing_number()
    by_share[s] = by_share.get(s, 0) + 1
print(f"instances: {N}  solvable: {yes}  unsolvable: {N-yes}  disagreements: {dis}  "
      f"(SAT also checked on {sat_checked})  sharing-number histogram: {dict(sorted(by_share.items()))}  "
      f"time: {time.time()-t0:.1f}s")
