"""Compiled search over game states on the smallest whole instances J(G) of the sharing-2 construction.

  J(single edge)  30 tiles  expected NOT solvable (an edge is not a cycle)
  J(triangle)     45 tiles  expected solvable

For each instance and each prune level of tiles/bruteforce.cpp (2 = reachability and dead-end
tiles only; 3 = plus the local parity rule) the search runs for at most the given time.
"UNDECIDED" means the time limit was hit: no claim.

usage: python3 tiles/experiments/share2_small_instances_cbrute.py [seconds=900]
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
from tiles.game import simulate
from tiles.cbrute import solve_c
from tiles.reduction_share2 import build

LIMIT = float(sys.argv[1]) if len(sys.argv) > 1 else 900
for label, n, edges, expect in [("J(single edge)", 2, [(0, 1)], False), ("J(triangle)", 3, [(0, 1), (1, 2), (0, 2)], True)]:
    inst, _ = build(n, edges)
    if inst.n > 31:
        print(f"{label:16s} tiles={inst.n}: too large for the compiled solver (31 tiles max), skipped", flush=True)
        continue
    for lvl in (3, 2):
        ans, walk, info = solve_c(inst, LIMIT, 24, lvl)
        if ans is True:
            ok, msg = simulate(inst, walk)
            assert ok, msg
        verdict = {True: "SOLVABLE", False: "NOT SOLVABLE", None: "UNDECIDED"}[ans]
        print(f"{label:16s} tiles={inst.n} expected={'solvable' if expect else 'not solvable':12s} prune level {lvl}: {verdict:12s} [{info}]", flush=True)
