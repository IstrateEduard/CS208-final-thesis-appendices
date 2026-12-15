"""T5: my referee vs tiles.game.simulate on random instances and random move sequences (accepting
and rejecting).  T6: Theorem 4 parameter claims and the pair table of Section 1.  T7: Theorem 5 on
a few graphs that are NOT connected / NOT cubic (uses tiles.static_sat.static_feasible, which rests
on Facts 1-3 of the companion note)."""
import random, sys, time, itertools
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
import checks, myref
from checks import params, ham_cycles
from tiles.game import Instance, simulate
from tiles import reduction_share2 as R
from tiles.static_sat import static_feasible
rng = random.Random(55)
t0 = time.time()

# ---- T5 referee cross-check
agree = acc = rej = 0
for it in range(20000):
    nt = rng.randint(2, 8); nf = rng.randint(1, 8)
    tiles = [set() for _ in range(nt)]
    for f in range(nf):
        k = rng.choice([2, 2, 4, 3, 6]); k = min(k, nt)
        for t in rng.sample(range(nt), k): tiles[t].add(f)
    inst = Instance(tiles)
    T = {i: set(tiles[i]) for i in range(nt)}
    # greedy random walk that tries to be legal most of the time
    board = [set(t) for t in tiles]
    cur = rng.randrange(nt); seq = [cur]
    for _ in range(rng.randint(0, 14)):
        opts = [j for j in range(nt) if j != cur and board[cur] & board[j]]
        if opts and rng.random() < 0.93: nx_ = rng.choice(opts)
        else: nx_ = rng.randrange(nt)          # may be illegal: teleport or same tile
        c = board[cur] & board[nx_] if nx_ != cur else set()
        board[cur] -= c; board[nx_] -= c
        cur = nx_; seq.append(cur)
    ok1, m1, _ = myref.play(T, seq)
    ok2, m2 = simulate(inst, seq)
    if ok1 != ok2:
        print("REFEREE DISAGREEMENT", tiles, seq, m1, m2); sys.exit(1)
    acc += ok1; rej += (not ok1)
print(f"T5 referee cross-check: 20000 random (instance, sequence) pairs; accepted {acc}, rejected {rej}; disagreements 0  [{time.time()-t0:.0f}s]")

# ---- T6 parameters + table
def classify(X, Y, port_used):
    """Common features according to the table of Section 1 (transcribed by hand)."""
    (a, v, *ra), (b, w, *rb) = X, Y
    return None
graphs = []
for g in graph_atlas_g():
    n = g.number_of_nodes()
    if 3 <= n <= 7 and nx.is_connected(g) and max(d for _, d in g.degree()) <= 3:
        graphs.append((f"atlas#{g.name}", g))
n_atlas = len(graphs)
for name, g in {"K4": nx.complete_graph(4), "K3,3": nx.complete_bipartite_graph(3, 3), "prism": nx.circular_ladder_graph(3), "cube": nx.cubical_graph(),
                "petersen": nx.petersen_graph(), "heawood": nx.heawood_graph(), "pappus": nx.pappus_graph(), "dodecahedron": nx.dodecahedral_graph()}.items():
    graphs.append((name, g))
for n in (8, 10, 12, 20, 40):
    for r in range(5): graphs.append((f"cubic{n}", nx.random_regular_graph(3, n, seed=rng.randrange(10**9))))
graphs += [("3 isolated vertices", nx.empty_graph(3)), ("2 triangles", nx.disjoint_union(nx.complete_graph(3), nx.complete_graph(3))),
           ("triangle + K1", nx.disjoint_union(nx.complete_graph(3), nx.empty_graph(1))), ("K4 + K4", nx.disjoint_union(nx.complete_graph(4), nx.complete_graph(4)))]
bad = 0; cubic_cnt = 0
for name, g in graphs:
    g = nx.convert_node_labels_to_integers(g)
    n = g.number_of_nodes(); edges = sorted(tuple(sorted(e)) for e in g.edges())
    T, N, port = myref.build_J(n, edges)
    inst, index = R.build(n, edges)
    assert {t: set(inst.tiles[i]) for t, i in index.items()} == T, "builder mismatch"
    p = params(T, N, n, edges)
    cubic = all(d == 3 for _, d in g.degree())
    ok = (p["tiles"] == 15 * n and p["share"] == 2 and inst.sharing_number() == 2 and set(p["featdeg"]) <= {2, 4} and max(p["tilesizes"]) <= 7
          and set(p["tilesizes"]) <= {2, 4, 6, 7})
    if cubic:
        cubic_cnt += 1
        ok &= (p["featdeg"] == [2, 4] and p["tilesizes"] == [2, 4, 7])
    size = sum(len(s) for s in T.values())
    ok &= (size == 66 * n + 4 * len(edges))
    # the table of Section 1, transcribed
    exp = {}
    def E(X, Y, f): exp.setdefault(frozenset((X, Y)), set()).add(f)
    for v in range(n):
        P = lambda k: ("P", v, k); Q = lambda k: ("Q", v, k); Z = lambda k: ("Z", v, k)
        for k in (1, 2, 3):
            E(P(k), Q(k), ("h", v, k)); E(P(k), Z(k), ("z", v, k)); E(Q(k), Z(k), ("z'", v, k))
        for (i, j) in myref.PAIRS:
            U = ("U", v, i, j); W = ("W", v, i, j); al = ("al", v, i, j); be = ("be", v, i, j)
            E(P(i), U, ("pu", v, i, j)); E(P(i), U, al)
            E(U, P(j), ("up", v, i, j)); E(U, P(j), be)
            E(Q(i), W, ("qw", v, i, j)); E(Q(i), W, be)
            E(W, Q(j), ("wq", v, i, j)); E(W, Q(j), al)
            E(U, W, al); E(U, W, be)
            E(P(i), W, al); E(P(i), Q(j), al); E(U, Q(j), al)
            E(U, Q(i), be); E(P(j), W, be); E(P(j), Q(i), be)
    for (u, w) in edges:
        k, m = port[(u, w)], port[(w, u)]
        x = ("x", u, w)
        E(("P", u, k), ("Q", u, k), x); E(("P", w, m), ("Q", w, m), x)
        for A in (("P", u, k), ("Q", u, k)):
            for B in (("P", w, m), ("Q", w, m)): E(A, B, x)
    ok &= (exp == p["table"])
    bad += (not ok)
    if not ok: print("PARAMETER/TABLE MISMATCH", name, p["share"], p["featdeg"], p["tilesizes"])
print(f"T6 parameters + Section-1 table: {len(graphs)} graphs ({n_atlas} = all connected graphs with 3..7 vertices and max degree <= 3; {cubic_cnt} cubic); mismatches {bad}  [{time.time()-t0:.0f}s]")
T, N, port = myref.build_J(3, [(0, 1), (0, 2), (1, 2)])
print("   example tiles (K3, vertex 0): P_1 =", sorted(T[("P", 0, 1)]), " U_12 =", sorted(T[("U", 0, 1, 2)]), " Z_1 =", sorted(T[("Z", 0, 1)]))

# ---- T7 Theorem 5 without 'connected' / 'cubic'
for name, g in [("3 isolated vertices", nx.empty_graph(3)), ("2 disjoint triangles", nx.disjoint_union(nx.complete_graph(3), nx.complete_graph(3))),
                ("triangle + isolated vertex", nx.disjoint_union(nx.complete_graph(3), nx.empty_graph(1))),
                ("triangle + pendant edge", nx.Graph([(0, 1), (1, 2), (0, 2), (2, 3)])),
                ("C4 + K1", nx.disjoint_union(nx.cycle_graph(4), nx.empty_graph(1))),
                ("path P3", nx.path_graph(3)), ("K1 (n=1, outside Thm 5)", nx.empty_graph(1)), ("K2 (n=2, outside Thm 5)", nx.complete_graph(2))]:
    g = nx.convert_node_labels_to_integers(g)
    n = g.number_of_nodes(); edges = sorted(tuple(sorted(e)) for e in g.edges())
    inst, index = R.build(n, edges)
    feas = static_feasible(inst) is not None
    ham = len(ham_cycles(n, edges)) > 0
    print(f"T7 {name:28s} n={n} m={len(edges)} hamiltonian={ham!s:5} parity+connectivity feasible={feas!s:5} {'agree' if ham == feas else 'DIFFER'}  [{time.time()-t0:.0f}s]", flush=True)
