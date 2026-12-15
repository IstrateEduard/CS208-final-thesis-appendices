"""Experiment E1: test the reduction against every small graph.

For every connected simple graph with 3..N vertices (networkx graph atlas,
complete up to 7 vertices) and maximum degree <= 3, build the Tiles instance
and decide teleport-free solvability with exact solvers that know nothing about
the proof.  Compare with brute-force Hamiltonicity.

usage: python3 tiles/experiments/reduction_small_graphs.py [N=6] [--sat]
"""
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
from tiles.game import simulate, solve
from tiles.satsolver import solve_sat
from tiles.reduction import build_instance, hamiltonian_cycle, solution_from_cycle

N = int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else 6
USE_SAT = "--sat" in sys.argv
MAXDEG = 3
t0 = time.time()
rows = []
mismatch = 0
for G in graph_atlas_g():
    n = G.number_of_nodes()
    if n < 3 or n > N or not nx.is_connected(G):
        continue
    if max(d for _, d in G.degree()) > MAXDEG:
        continue
    edges = sorted(tuple(sorted(e)) for e in G.edges())
    ham = hamiltonian_cycle(n, edges)
    inst = build_instance(n, edges)
    t1 = time.time()
    stats = {}
    sol = solve(inst, stats=stats)
    dt = time.time() - t1
    if sol is not None:
        ok, msg = simulate(inst, sol)
        assert ok, msg
    sat_agree = ""
    if USE_SAT:
        s2 = solve_sat(inst)
        if s2 is not None:
            ok, msg = simulate(inst, s2)
            assert ok, msg
        sat_agree = "sat=agree" if (s2 is not None) == (sol is not None) else "sat=DISAGREE"
        if "DISAGREE" in sat_agree:
            mismatch += 1
    if ham is not None:
        ok, msg = simulate(inst, solution_from_cycle(ham))
        assert ok, ("explicit walk failed", edges, msg)
    good = (sol is not None) == (ham is not None)
    mismatch += (not good)
    rows.append((n, len(edges), ham is not None, sol is not None, good))
    print(f"n={n} m={len(edges):2d} tiles={inst.n:2d} hamiltonian={str(ham is not None):5s} "
          f"solvable={str(sol is not None):5s} {'OK ' if good else 'MISMATCH'} "
          f"nodes={stats.get('nodes',0):8d} {dt:6.2f}s {sat_agree} edges={edges}", flush=True)
tot = len(rows)
print(f"\ngraphs tested: {tot}   hamiltonian: {sum(r[2] for r in rows)}   solvable: {sum(r[3] for r in rows)}"
      f"   mismatches: {mismatch}   time: {time.time()-t0:.1f}s")
