"""Check 4: search for a counterexample to 'only if', and comparison with tiles.static_sat.

For each graph G (max degree <= 3):
  ham  : own brute-force Hamiltonian-cycle test
  A    : own generic SAT search on my own J(G)   (feasible = some assignment of matchings to all
         features gives a connected pair graph with <= 2 odd tiles)
  B    : own structural search without SAT (per-gadget table + all edge subsets), with the minimum
         number of odd tiles over all connected spanning H
  C    : tiles.static_sat.static_feasible on the instance built by tiles.reduction_share2.build
  same : my J(G) and the code's J(G) are the same instance (same carrier set for every feature)
  Hset : (small graphs) the set of all active-edge sets H occurring in static solutions equals the
         set of Hamiltonian cycles of G
A counterexample would be a row with ham=False and A or B or C = True.
usage: python3 check4_search.py [group ...]
"""
import os, sys, time, random
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))))
sys.path.insert(0, ROOT)
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
import my_search
from my_gadget import build, random_ports
from tiles.static_sat import static_feasible
from tiles import reduction_share2

groups = sys.argv[1:] or ['small', 'named', 'atlas', 'cubic']
rng = random.Random(7)
tot = bad = nonham = 0
t00 = time.time()


def same_instance(n, edges):
    feat, tiles, port = build(n, edges)
    inst, index = reduction_share2.build(n, edges)
    def conv(t):  # code name -> my name
        return (t[1], t[0], t[2]) if t[0] in 'PQZ' else (t[1], t[0], (t[2], t[3]))
    inv = {i: conv(t) for t, i in index.items()}
    theirs = {}
    for i, fs in enumerate(inst.tiles):
        for f in fs:
            theirs.setdefault(f, set()).add(inv[i])
    mine = {f: set(ts) for f, ts in feat.items()}
    return sorted(map(lambda s: sorted(s, key=repr), mine.values())) == sorted(map(lambda s: sorted(s, key=repr), theirs.values())) \
        and len(inst.tiles) == len(tiles)


def run(label, G, do_H=False, do_C=True, extra_ports=0):
    global tot, bad, nonham
    G = nx.convert_node_labels_to_integers(G)
    n = G.number_of_nodes()
    edges = sorted(tuple(sorted(e)) for e in G.edges())
    assert max([d for _, d in G.degree()] + [0]) <= 3
    t0 = time.time()
    hc = my_search.ham_cycles(n, edges)
    ham = len(hc) > 0
    if n == 1:
        # OUTSIDE the scope of Theorem 5 (needs >= 3 vertices): a single gadget with no edges is
        # statically feasible (all links ride). Reported, not counted as a disagreement.
        A1 = my_search.sat_feasible(n, edges) is not None
        B1, mo = my_search.struct_feasible(n, edges)
        C1 = static_feasible(reduction_share2.build(n, edges)[0]) is not None
        print(f"{label:30s} n= 1 m= 0 ham=False A={A1} B={B1} minodd={mo} C={C1}  (outside Theorem 5: |V| < 3; not counted)")
        return
    solA = my_search.sat_feasible(n, edges)
    A = solA is not None
    B, minodd = my_search.struct_feasible(n, edges)
    C = None
    if do_C:
        inst, index = reduction_share2.build(n, edges)
        C = static_feasible(inst) is not None
    same = same_instance(n, edges)
    ok = (A == ham) and (B is None or B == ham) and (C is None or C == ham) and same
    note = ""
    if A:
        H = my_search.active_edges(solA[2])
        if H not in hc:
            ok = False; note += " WITNESS-H-NOT-HAM-CYCLE"
        if len(solA[1]) not in (0, 2): ok = False; note += " ODDCOUNT?"
    for r in range(extra_ports):   # arbitrary injective port numberings (more general than the note)
        port = random_ports(n, edges, rng)
        A2 = my_search.sat_feasible(n, edges, port) is not None
        B2, _ = my_search.struct_feasible(n, edges, port)
        if A2 != ham or (B2 is not None and B2 != ham):
            ok = False; note += f" PORTS#{r}:A={A2},B={B2}"
    if do_H:
        found = my_search.sat_all_H(n, edges)
        Hs = set(h for h, _ in found)
        if Hs != hc or len(found) != len(hc):
            ok = False; note += f" HSET-MISMATCH({len(Hs)} vs {len(hc)})"
        else:
            note += f" Hset==hamcycles({len(hc)})"
    tot += 1; bad += (not ok); nonham += (not ham)
    print(f"{label:30s} n={n:2d} m={len(edges):2d} ham={str(ham):5s} A={str(A):5s} B={str(B):5s} minodd={str(minodd):4s} "
          f"C={str(C):5s} same_inst={same} {'OK' if ok else 'DISAGREE'}{note}  [{time.time()-t0:.1f}s]", flush=True)


def tietze():
    G = nx.Graph()
    # Tietze graph: 12 vertices, cubic, non-Hamiltonian (Petersen with one vertex replaced by a triangle)
    P = nx.petersen_graph()
    nb = list(P[0])
    P.remove_node(0)
    P.add_edges_from([(10, 11), (11, 12), (10, 12), (10, nb[0]), (11, nb[1]), (12, nb[2])])
    return P

def bridged(extra):
    G = nx.Graph()
    def half(off):
        H = nx.relabel_nodes(nx.complete_graph(4), {i: off + i for i in range(4)})
        H.remove_edge(off, off + 1)
        H.add_edge(off, off + 4); H.add_edge(off + 4, off + 1)
        return H, off + 4
    H1, a = half(0); H2, b = half(10)
    G.update(H1); G.update(H2)
    if extra == 0:
        G.add_edge(a, b)
    else:
        G.add_edge(a, 20); G.add_edge(b, 21)
        G.add_edges_from([(20, 22), (20, 23), (21, 22), (21, 23), (22, 23)])
    return G

def spider(a, b, c):
    G = nx.Graph(); nxt = 1
    for L in (a, b, c):
        prev = 0
        for _ in range(L):
            G.add_edge(prev, nxt); prev = nxt; nxt += 1
    return G

def theta(a, b, c):
    """two vertices joined by three internally disjoint paths with a, b, c inner vertices"""
    G = nx.Graph(); nxt = 2
    for L in (a, b, c):
        prev = 0
        for _ in range(L):
            G.add_edge(prev, nxt); prev = nxt; nxt += 1
        G.add_edge(prev, 1)
    return G

if 'small' in groups:
    print("# group small: trees, degree 0/1/2 vertices, |V| <= 3, disconnected graphs, bridges, cut vertices")
    S = {
        "K1 (1 vertex)": nx.empty_graph(1), "2 isolated vertices": nx.empty_graph(2), "K2": nx.path_graph(2),
        "3 isolated vertices": nx.empty_graph(3), "K2 + isolated": nx.disjoint_union(nx.path_graph(2), nx.empty_graph(1)),
        "path P3": nx.path_graph(3), "triangle K3": nx.complete_graph(3),
        "K3 + isolated vertex": nx.disjoint_union(nx.complete_graph(3), nx.empty_graph(1)),
        "K3 + K3 (disconnected)": nx.disjoint_union(nx.complete_graph(3), nx.complete_graph(3)),
        "K4 + K4 (disconnected)": nx.disjoint_union(nx.complete_graph(4), nx.complete_graph(4)),
        "C4 + K2 (disconnected)": nx.disjoint_union(nx.cycle_graph(4), nx.path_graph(2)),
        "path P4": nx.path_graph(4), "path P5": nx.path_graph(5), "path P7": nx.path_graph(7),
        "claw K1,3": nx.star_graph(3), "spider(1,1,2)": spider(1, 1, 2), "spider(2,2,2)": spider(2, 2, 2),
        "binary tree depth 2 (7 v)": nx.balanced_tree(2, 2), "caterpillar": nx.Graph([(0,1),(1,2),(2,3),(1,4),(2,5)]),
        "C4": nx.cycle_graph(4), "C5": nx.cycle_graph(5), "C7": nx.cycle_graph(7),
        "triangle + pendant (paw)": nx.Graph([(0,1),(1,2),(0,2),(2,3)]),
        "C4 + pendant": nx.Graph([(0,1),(1,2),(2,3),(3,0),(0,4)]),
        "two triangles + bridge": nx.Graph([(0,1),(1,2),(0,2),(3,4),(4,5),(3,5),(2,3)]),
        "two C4 + bridge": nx.Graph([(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,7),(7,4),(0,4)]),
        "two triangles joined by path": nx.Graph([(0,1),(1,2),(0,2),(3,4),(4,5),(3,5),(2,6),(6,3)]),
        "K2,3": nx.complete_bipartite_graph(2, 3), "theta(1,2,2)": theta(1, 2, 2), "theta(2,2,2)": theta(2, 2, 2),
        "theta(0,1,1) = K4-e": theta(0, 1, 1), "theta(0,2,3)": theta(0, 2, 3), "theta(1,1,3)": theta(1, 1, 3),
        "K4": nx.complete_graph(4), "K4 with one edge subdivided": nx.Graph([(0,1),(0,2),(0,3),(1,2),(1,3),(2,4),(4,3)]),
        "6-vertex graph with a degree-3 cut structure": nx.Graph([(0,1),(0,2),(0,3),(1,4),(2,4),(3,5),(5,4)]),
        "ladder L4 (8 v)": nx.ladder_graph(4), "ladder + pendant": nx.Graph(list(nx.ladder_graph(3).edges()) + [(0, 6)]),
        "K3,3 minus edge": nx.Graph([e for e in nx.complete_bipartite_graph(3, 3).edges() if e != (0, 3)]),
        "cube minus vertex": nx.Graph(nx.cubical_graph().subgraph(range(1, 8))),
        "petersen minus vertex": nx.Graph(nx.petersen_graph().subgraph(range(1, 10))),
        "petersen minus edge": nx.Graph([e for e in nx.petersen_graph().edges() if e != (0, 1)]),
    }
    for name, G in S.items():
        run(name, G, do_H=(G.number_of_edges() <= 12), extra_ports=2)

if 'named' in groups:
    print("# group named: cubic graphs")
    N = {
        "K4": nx.complete_graph(4), "K3,3": nx.complete_bipartite_graph(3, 3), "prism": nx.circular_ladder_graph(3),
        "cube": nx.cubical_graph(), "petersen": nx.petersen_graph(), "bridged-10 (cubic, bridge)": bridged(0),
        "tietze (cubic non-Ham)": tietze(), "bridged-14 (cubic, bridge)": bridged(1),
        "heawood": nx.heawood_graph(), "frucht": nx.frucht_graph(), "moebius-kantor": nx.moebius_kantor_graph(),
        "pappus": nx.pappus_graph(), "dodecahedron": nx.dodecahedral_graph(), "desargues": nx.desargues_graph(),
    }
    for name, G in N.items():
        run(name, G, do_H=(G.number_of_nodes() <= 10), extra_ports=(2 if G.number_of_nodes() <= 12 else 0))

if 'big' in groups:
    print("# group big: larger non-Hamiltonian cubic graphs (A and C only; B skipped when m > 20)")
    def flower_snark(k):
        G = nx.Graph()
        for i in range(k):
            a, b, c, d = (0, i), (1, i), (2, i), (3, i)
            G.add_edges_from([(a, b), (a, c), (a, d)])
            j = (i + 1) % k
            G.add_edge(b, (1, j))
            if i < k - 1:
                G.add_edge(c, (2, j)); G.add_edge(d, (3, j))
            else:
                G.add_edge(c, (3, 0)); G.add_edge(d, (2, 0))
        return G
    def coxeter():
        G = nx.Graph()
        for i in range(7):
            G.add_edges_from([(('a', i), ('s', i)), (('b', i), ('s', i)), (('c', i), ('s', i))])
            G.add_edge(('a', i), ('a', (i + 1) % 7)); G.add_edge(('b', i), ('b', (i + 2) % 7)); G.add_edge(('c', i), ('c', (i + 3) % 7))
        return G
    for name, G in {"flower snark J5 (20 v)": flower_snark(5), "coxeter (28 v)": coxeter(),
                    "heawood again (Ham control)": nx.LCF_graph(14, [5, -5], 7)}.items():
        assert all(d == 3 for _, d in G.degree())
        run(name, G)

if 'atlas' in groups:
    print("# group atlas: every graph with 3..7 vertices and max degree <= 3, connected, plus the DISCONNECTED ones with 3..6 vertices")
    for G in graph_atlas_g():
        n = G.number_of_nodes()
        if n < 3 or max(d for _, d in G.degree()) > 3:
            continue
        conn = nx.is_connected(G)
        if conn or n <= 6:
            run(f"atlas#{G.name}{'' if conn else ' (disc)'}", G, do_C=True)

if 'cubic' in groups:
    for n, samples in ((8, 400), (10, 1500)):
        classes = []
        for s in range(samples):
            G = nx.random_regular_graph(3, n, seed=rng.randrange(10**9))
            if not nx.is_connected(G):
                continue
            h = nx.weisfeiler_lehman_graph_hash(G)
            if any(h == h2 and nx.is_isomorphic(G, G2) for h2, G2 in classes):
                continue
            classes.append((h, G))
        print(f"# group cubic: connected cubic graphs on {n} vertices found by sampling: {len(classes)} isomorphism classes")
        for k, (_, G) in enumerate(classes):
            run(f"cubic{n}#{k}", G)

print(f"\ngraphs: {tot}  non-Hamiltonian: {nonham}  Hamiltonian: {tot-nonham}  disagreements: {bad}  time: {time.time()-t00:.1f}s")
