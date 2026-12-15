"""Second, SAT-free exact method for J(G), and a direct check of Lemma 1.

For J(G) the only features on 4 tiles are the 6 internal links per vertex and one external link
per edge. A tile's set of partners depends only on the links on that tile, so the degrees of the
15 tiles of the gadget at v depend only on v's 6 internal links and the states of the external
links at v. For every vertex and every combination of states of its external links I enumerate
all 3^6 internal states and record the minimum number of odd tiles in that gadget. Then I
enumerate ALL 3^|E| states of the external links (depth-first, pruning when the vertices whose
links are all fixed already need more than 2 odd tiles) and test connectivity of P directly.
Everything is computed from the instance by counting distinct partners (Fact 3); the formulas of
Lemma 1 are not used, they are compared against the counts.
"""
import itertools, sys
import networkx as nx
from builder import build
from structural import matchings

IJ = [(1, 2), (1, 3), (2, 3)]


def gadget_tables(G, inst, idx, ports):
    """tab[v][ext_state_tuple] = (min odd tiles in gadget v, number of internal states reaching it)."""
    carriers = {}
    for i, t in enumerate(inst.tiles):
        for f in t:
            carriers.setdefault(f, []).append(i)
    tab = {}
    lemma1_bad = 0
    lemma1_checked = 0
    for v in G:
        tiles_v = [i for (w, t), i in idx.items() if w == v]
        forced = {i: set() for i in tiles_v}
        for f, c in carriers.items():
            if len(c) == 2 and c[0] in forced:
                forced[c[0]].add(c[1]); forced[c[1]].add(c[0])
        ilinks = [("al", v, i, j) for (i, j) in IJ] + [("be", v, i, j) for (i, j) in IJ]
        iopts = [list(matchings(sorted(carriers[f]))) for f in ilinks]
        nbrs = sorted(G[v], key=lambda w: ports[v][w])
        xfeats = [("x",) + tuple(sorted((v, w), key=str)) for w in nbrs]
        xopts = [list(matchings(sorted(carriers[f]))) for f in xfeats]
        tab[v] = {}
        for xs in itertools.product(*[range(3) for _ in xfeats]):
            best = (99, 0)
            base = {i: set(forced[i]) for i in tiles_v}
            X = {1: 0, 2: 0, 3: 0}
            for f, o, s, w in zip(xfeats, xopts, xs, nbrs):
                act = False
                for (a, b) in o[s]:
                    if a in base: base[a].add(b)
                    if b in base: base[b].add(a)
                    if (a in base) != (b in base): act = True
                X[ports[v][w]] = int(act)
            for choice in itertools.product(*[range(3) for _ in ilinks]):
                part = {i: set(s) for i, s in base.items()}
                for o, s in zip(iopts, choice):
                    for (a, b) in o[s]:
                        part[a].add(b); part[b].add(a)
                deg = {i: len(part[i]) for i in tiles_v}
                nodd = sum(d % 2 for d in deg.values())
                if nodd < best[0]:
                    best = (nodd, 1)
                elif nodd == best[0]:
                    best = (nodd, best[1] + 1)
                # ---- Lemma 1 comparison ----
                A = {}; B = {}; M = {}
                for q, (i, j) in enumerate(IJ):
                    al = iopts[q][choice[q]]; be = iopts[q + 3][choice[q + 3]]
                    def has(m, t1, t2):
                        a, b = idx[(v, t1)], idx[(v, t2)]
                        return (min(a, b), max(a, b)) in [(min(x, y), max(x, y)) for x, y in m]
                    A[(i, j)] = 0 if has(al, "P%d" % i, "U%d%d" % (i, j)) else 1
                    B[(i, j)] = 0 if has(be, "U%d%d" % (i, j), "P%d" % j) else 1
                    M[(i, j)] = int(has(al, "U%d%d" % (i, j), "W%d%d" % (i, j)) and has(be, "U%d%d" % (i, j), "W%d%d" % (i, j)))
                pred = {}
                for k in (1, 2, 3):
                    pred["Z%d" % k] = 2
                for (i, j) in IJ:
                    pred["U%d%d" % (i, j)] = pred["W%d%d" % (i, j)] = 2 + A[(i, j)] + B[(i, j)] - M[(i, j)]
                pred["P1"] = 4 + X[1] + A[(1, 2)] + A[(1, 3)]; pred["Q1"] = 4 + X[1] + B[(1, 2)] + B[(1, 3)]
                pred["P2"] = 4 + X[2] + B[(1, 2)] + A[(2, 3)]; pred["Q2"] = 4 + X[2] + A[(1, 2)] + B[(2, 3)]
                pred["P3"] = 4 + X[3] + B[(1, 3)] + B[(2, 3)]; pred["Q3"] = 4 + X[3] + A[(1, 3)] + A[(2, 3)]
                lemma1_checked += 1
                if any(deg[idx[(v, t)]] != pred[t] for t in pred):
                    lemma1_bad += 1
            tab[v][xs] = best
    return tab, lemma1_checked, lemma1_bad


def feasible_enum(G, ports=None):
    inst, idx, ports = build(G, ports)
    tab, l1n, l1bad = gadget_tables(G, inst, idx, ports)
    carriers = {}
    for i, t in enumerate(inst.tiles):
        for f in t:
            carriers.setdefault(f, []).append(i)
    forced_pairs = [tuple(c) for f, c in carriers.items() if len(c) == 2]
    edges = list(G.edges())
    efeat = [("x",) + tuple(sorted(e, key=str)) for e in edges]
    eopts = [list(matchings(sorted(carriers[f]))) for f in efeat]
    # order edges; a vertex is "closed" after its last edge
    last = {}
    for q, (u, v) in enumerate(edges):
        last[u] = q; last[v] = q
    closing = {q: [v for v in G if last.get(v) == q] for q in range(len(edges))}
    iso = [v for v in G if G.degree(v) == 0]
    state = [None] * len(edges)
    found = []
    counted = [0]

    eindex = {}
    for q, (u, v) in enumerate(edges):
        eindex[(u, v)] = q; eindex[(v, u)] = q
    ext_idx = {v: [eindex[(v, w)] for w in sorted(G[v], key=lambda w: ports[v][w])] for v in G}

    def ext_tuple(v):
        return tuple(state[q] for q in ext_idx[v])

    def connected():
        parent = list(range(inst.n))
        def find(a):
            while parent[a] != a:
                parent[a] = parent[parent[a]]; a = parent[a]
            return a
        for a, b in forced_pairs:
            parent[find(a)] = find(b)
        for q in range(len(edges)):
            for a, b in eopts[q][state[q]]:
                parent[find(a)] = find(b)
        # internal links only join tiles of one gadget; adding them can only merge further, and
        # for an exact test we must not rely on that, so check: are gadgets already connected
        # by forced pairs?  (asserted separately in main); here connectivity of P is exact when so.
        return len({find(a) for a in range(inst.n)}) == 1

    base = sum(tab[v][()][0] for v in iso)

    def rec(q, odd):
        if odd > 2:
            return
        if q == len(edges):
            counted[0] += 1
            if connected():
                found.append(tuple(state))
            return
        for s in range(3):
            state[q] = s
            add = sum(tab[v][ext_tuple(v)][0] for v in closing[q])
            rec(q + 1, odd + add)
        state[q] = None

    rec(0, base)
    return bool(found), found, tab, (l1n, l1bad), counted[0]


def gadget_internally_connected(G):
    inst, idx, ports = build(G)
    carriers = {}
    for i, t in enumerate(inst.tiles):
        for f in t:
            carriers.setdefault(f, []).append(i)
    H = nx.Graph(); H.add_nodes_from(range(inst.n))
    for f, c in carriers.items():
        if len(c) == 2:
            H.add_edge(*c)
    comps = list(nx.connected_components(H))
    return len(comps) == G.number_of_nodes() and all(len(c) == 15 for c in comps)


if __name__ == "__main__":
    from networkx.generators.atlas import graph_atlas_g
    from walk import is_hamiltonian
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    # table of minimum odd counts by number of used ports / active pattern (K4 vertex 0 = 3 ports)
    G = nx.complete_graph(4)
    inst, idx, ports = build(G)
    tab, n1, bad1 = gadget_tables(G, inst, idx, ports)
    print("Lemma 1 degree formulas: %d (vertex, state) combinations compared on K4, %d disagreements" % (n1, bad1))
    print("K4 vertex 0: external state (0=ride,1,2=active) -> (min #odd tiles in gadget, #internal states attaining it)")
    for xs, b in sorted(tab[0].items()):
        print("   ", xs, "s_v=%d" % sum(1 for s in xs if s), "->", b)
    bad = 0; rows = 0; l1tot = 0; l1badtot = 0
    for gi, G in enumerate(graph_atlas_g()):
        n = G.number_of_nodes()
        if n < 3 or n > NMAX or not nx.is_connected(G) or max(d for _, d in G.degree()) > 3:
            continue
        assert gadget_internally_connected(G)
        fe, found, tab, (l1n, l1bad), cnt = feasible_enum(G)
        ham = is_hamiltonian(G)
        rows += 1; l1tot += l1n; l1badtot += l1bad
        if fe != ham:
            bad += 1
            print("MISMATCH atlas#%d edges=%s ham=%s feasible=%s ext states=%s" % (gi, sorted(G.edges()), ham, fe, found[:3]))
    print("SAT-free enumeration: graphs=%d mismatches=%d; Lemma 1 comparisons=%d disagreements=%d" % (rows, bad, l1tot, l1badtot))
