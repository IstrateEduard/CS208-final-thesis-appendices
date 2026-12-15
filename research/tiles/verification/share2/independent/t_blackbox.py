"""Final cross-check against the project's own tiles.game (used as a black box only)."""
import sys, random, os
sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", "..", "..", "..")))
import networkx as nx
from tiles.game import Instance, simulate, solve
from engine import Inst, referee, brute
from builder import build
from walk import ham_cycles, build_walk

rng = random.Random(5)
# 1. random small instances: my brute force vs tiles.game.solve
agree = dis = 0
for it in range(1500):
    nt = rng.randint(3, 7); nf = rng.randint(2, 7)
    tiles = [set() for _ in range(nt)]
    for f in range(nf):
        k = rng.choice([2, 2, 4]) if nt >= 4 else 2
        for i in rng.sample(range(nt), k):
            tiles[i].add("f%d" % f)
    a = brute(Inst(tiles))[0]
    w = solve(Instance(tiles))
    b = w is not None
    if a == b: agree += 1
    else: dis += 1; print("DISAGREE", tiles, a, b)
    if w is not None and len(w) and not referee(Inst(tiles), list(w))[0]:
        dis += 1; print("tiles.game.solve walk rejected by my referee", tiles, w)
print("random instances: my brute force vs tiles.game.solve: agree=%d disagree=%d" % (agree, dis))

# 2. my Section-4 walks replayed by tiles.game.simulate
n_ok = n_all = 0
for name, G in [("C3", nx.cycle_graph(3)), ("K4", nx.complete_graph(4)), ("K33", nx.complete_bipartite_graph(3, 3)),
                ("prism", nx.circular_ladder_graph(3)), ("heawood", nx.heawood_graph()),
                ("dodecahedron", nx.dodecahedral_graph())]:
    inst, idx, ports = build(G)
    other = Instance([set(map(str, t)) for t in inst.tiles], names=inst.names)
    cycs = ham_cycles(G)[:10] if G.number_of_nodes() <= 14 else [nx.algorithms.tournament.hamiltonian_path] and []
    if not cycs:
        # dodecahedron: find one Hamiltonian cycle by simple DFS
        from walk import is_hamiltonian
        nodes = sorted(G); s = nodes[0]; path = [s]; used = {s}
        def rec():
            if len(path) == len(nodes): return G.has_edge(path[-1], s)
            for w in G[path[-1]]:
                if w not in used:
                    used.add(w); path.append(w)
                    if rec(): return True
                    path.pop(); used.discard(w)
            return False
        assert rec(); cycs = [list(path)]
    for c in cycs:
        for rep in range(3):
            w, msg = build_walk(G, idx, ports, c, rng if rep else None)
            n_all += 1
            a = referee(inst, w)[0]; b = simulate(other, w)[0]
            n_ok += (a and b)
            if not (a and b): print("REJECTED", name, c, a, b)
print("Section-4 walks accepted by both referees: %d/%d" % (n_ok, n_all))

# 3. one-vertex gadget
inst, idx, ports = build(nx.empty_graph(1))
other = Instance([set(map(str, t)) for t in inst.tiles], names=inst.names)
w1 = [int(x) for x in "0 3 1 4 2 3 6 0 12 3 13 0 9 1 7 4 9 12 4 14 1 11 2 5 8 2 10 5 11 14 5 13 10 0".split()]
print("K1 walk found by my C++ brute force: my referee", referee(inst, w1), "| tiles.game.simulate", simulate(other, w1))
try:
    w = solve(other, node_limit=3000000)
    print("tiles.game.solve on J(K1):", "solvable" if w is not None else "not solvable", "| my referee on its walk:", referee(inst, list(w)) if w else None)
except RuntimeError as e:
    print("tiles.game.solve on J(K1): node limit hit:", e)
