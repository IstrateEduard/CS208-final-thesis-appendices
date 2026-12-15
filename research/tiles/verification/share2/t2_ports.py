"""T2: every port pattern.
(A) my own J(G) with EVERY injective port assignment (also degree-2 vertices on ports {1,3},{2,3},
    which is more general than the note's 'number the edges 1,2,(3)'), all directed Hamiltonian cycles.
(B) the code's build/solution_from_cycle under ALL vertex relabelings (ports = sorted neighbour order)."""
import random, sys, itertools, time
import networkx as nx
import checks
from checks import check, ham_cycles, STATS
rng = random.Random(22)
t0 = time.time()

def all_port_maps(n, edges):
    nb = {v: [] for v in range(n)}
    for u, w in edges:
        nb[u].append(w); nb[w].append(u)
    per = [list(itertools.permutations((1, 2, 3), len(nb[v]))) for v in range(n)]
    for combo in itertools.product(*per):
        yield {(v, u): combo[v][k] for v in range(n) for k, u in enumerate(nb[v])}

G = {"K3": nx.complete_graph(3), "C4": nx.cycle_graph(4), "K4-e": nx.Graph([(0,1),(1,2),(2,3),(3,0),(0,2)]),
     "K4": nx.complete_graph(4), "C5": nx.cycle_graph(5)}
for name, g in G.items():
    n = g.number_of_nodes(); edges = sorted(tuple(sorted(e)) for e in g.edges())
    cyc = ham_cycles(n, edges)
    cnt = 0
    for pm in all_port_maps(n, edges):
        for c in cyc:
            check(n, edges, c, port=pm, rng=rng, n_fleury=1, n_splice=0, n_code=0, compare_code=False)
            cnt += 1
    print(f"(A) {name:5s} all port maps x directed cycles = {cnt:6d} instances: all checks passed  [{time.time()-t0:.0f}s]", flush=True)
# sampled port maps on bigger graphs
for name, g in {"prism": nx.circular_ladder_graph(3), "K3,3": nx.complete_bipartite_graph(3, 3), "cube": nx.cubical_graph(),
                "C6+chords": nx.Graph([(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,3)]), "C8+2chords": nx.Graph([(i,(i+1)%8) for i in range(8)]+[(0,4),(1,6)])}.items():
    g = nx.convert_node_labels_to_integers(g)
    n = g.number_of_nodes(); edges = sorted(tuple(sorted(e)) for e in g.edges())
    cyc = ham_cycles(n, edges)
    nb = {v: [] for v in range(n)}
    for u, w in edges:
        nb[u].append(w); nb[w].append(u)
    cnt = 0
    for _ in range(600):
        pm = {}
        for v in range(n):
            ks = rng.sample((1, 2, 3), len(nb[v]))
            for k, u in zip(ks, nb[v]): pm[(v, u)] = k
        c = rng.choice(cyc); s = rng.randrange(n)
        check(n, edges, c[s:] + c[:s], port=pm, rng=rng, n_fleury=1, n_splice=0, n_code=0, compare_code=False)
        cnt += 1
    print(f"(A) {name:10s} random port maps: {cnt} instances passed  [{time.time()-t0:.0f}s]", flush=True)
print("(A) port patterns seen (a,b,used ports):", len(STATS["patterns"]), sorted(STATS["patterns"]))
STATS["patterns"] = set()
# (B) code's construction under all relabelings
for name, g in {"K4": nx.complete_graph(4), "K4-e": nx.Graph([(0,1),(1,2),(2,3),(3,0),(0,2)]), "C5+chord": nx.Graph([(0,1),(1,2),(2,3),(3,4),(4,0),(0,2)]),
                "prism": nx.circular_ladder_graph(3), "K3,3": nx.complete_bipartite_graph(3, 3),
                "C6+2chords": nx.Graph([(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,3),(1,4)])}.items():
    n = g.number_of_nodes(); base = sorted(tuple(sorted(e)) for e in g.edges())
    cnt = 0
    for perm in itertools.permutations(range(n)):
        edges = sorted(tuple(sorted((perm[u], perm[w]))) for u, w in base)
        cyc = ham_cycles(n, edges)
        for c in cyc:
            check(n, edges, c, rng=rng, n_fleury=0, n_splice=0, n_code=1, light=True)
            cnt += 1
    print(f"(B) {name:10s} all {len(list(itertools.permutations(range(n))))} relabelings x directed cycles = {cnt} instances: code walk accepted by both referees  [{time.time()-t0:.0f}s]", flush=True)
print("(B) port patterns seen:", sorted(STATS["patterns"]))
print("totals: instances", STATS["instances"], "random circuits", STATS["circuits"], "code walks", STATS["code_walks"])
