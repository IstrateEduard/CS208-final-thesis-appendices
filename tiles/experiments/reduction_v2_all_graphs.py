"""Experiment E2: the 3-tiles-per-vertex reduction on EVERY small connected graph.

For each connected simple graph with 2..N vertices (graph atlas), build the
instance and decide teleport-free solvability by exhaustive search.  Compare
with "G has a spanning closed trail" (= Hamiltonian cycle when max degree <= 3).
Also replays the explicit walk from the proof whenever a trail exists.

usage: python3 tiles/experiments/reduction_v2_all_graphs.py [N=5] [maxdeg=99]
"""
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
from tiles.game import simulate, solve
from tiles.reduction import hamiltonian_cycle
from tiles.reduction_v2 import build_instance, spanning_closed_trail, solution_from_closed_trail

N = int(sys.argv[1]) if len(sys.argv) > 1 else 5
MAXDEG = int(sys.argv[2]) if len(sys.argv) > 2 else 99
t0 = time.time()
tot = mism = n_yes = n_cubicish = 0
for G in graph_atlas_g():
    n = G.number_of_nodes()
    if n < 2 or n > N or not nx.is_connected(G):
        continue
    maxdeg = max(d for _, d in G.degree())
    if maxdeg > MAXDEG:
        continue
    edges = sorted(tuple(sorted(e)) for e in G.edges())
    trail = spanning_closed_trail(n, edges)
    ham = hamiltonian_cycle(n, edges)
    if maxdeg <= 3:
        n_cubicish += 1
        assert (trail is not None) == (ham is not None), "spanning closed trail != Hamiltonian cycle at max degree 3 ?!"
    inst = build_instance(n, edges)
    if trail is not None:
        ok, msg = simulate(inst, solution_from_closed_trail(trail))
        assert ok, ("explicit walk failed", edges, trail, msg)
    t1 = time.time()
    stats = {}
    sol = solve(inst, stats=stats)
    dt = time.time() - t1
    if sol is not None:
        ok, msg = simulate(inst, sol)
        assert ok, msg
    good = (sol is not None) == (trail is not None)
    tot += 1
    mism += (not good)
    n_yes += (sol is not None)
    print(f"n={n} m={len(edges):2d} maxdeg={maxdeg} tiles={inst.n:2d} share={inst.sharing_number()} "
          f"closed_trail={str(trail is not None):5s} hamiltonian={str(ham is not None):5s} "
          f"solvable={str(sol is not None):5s} {'OK ' if good else 'MISMATCH'} nodes={stats.get('nodes',0):8d} "
          f"{dt:6.2f}s edges={edges}", flush=True)
print(f"\ngraphs tested: {tot} (of which max degree <= 3: {n_cubicish})   solvable: {n_yes}   "
      f"mismatches: {mism}   time: {time.time()-t0:.1f}s")
