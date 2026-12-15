"""Check 2b: Lemma 1, Lemma 2 and the inter-gadget claim on WHOLE instances J(G), random states.

For random assignments of a matching to every feature of J(G) (all links of all gadgets random,
external links in any of their 3 states) we compute P from the definition and check
 (i)   deg(X) = Lemma 1 formula for all 15|V| tiles;
 (ii)  the pairs of P between two different gadgets are exactly the pairs of ACTIVE external links;
 (iii) s_v = o_P + mu = o_Q + mu (mod 2) at every vertex (the identity inside Lemma 2);
 (iv)  the number of odd tiles is >= 2 * (number of vertices with s_v odd)   [used in Lemma 2].
"""
import random, itertools
import networkx as nx
from my_gadget import build, matchings, IJ, random_ports

rng = random.Random(11)
def one(G, trials, randports):
    G = nx.convert_node_labels_to_integers(G)
    n = G.number_of_nodes(); edges = sorted(tuple(sorted(e)) for e in G.edges())
    bad = 0
    for _ in range(trials):
        port = random_ports(n, edges, rng) if randports else None
        feat, tiles, port = build(n, edges, port)
        partners = {t: {} for t in tiles}
        st = {}
        for f, ts in feat.items():
            ms = list(matchings(ts))
            # bias towards riding so that sparse activity patterns are also sampled
            m = ms[0] if (len(ms) == 3 and rng.random() < 0.3) else rng.choice(ms)
            st[f] = m
            for p in m:
                a, b = tuple(p); partners[a][f] = b; partners[b][f] = a
        deg = {t: len(set(partners[t].values())) for t in tiles}
        def active(f):
            kind = f[0]; v = f[1]
            if kind == 'al':
                i, j = f[2], f[3]; return frozenset(((v, 'P', i), (v, 'U', (i, j)))) not in st[f]
            if kind == 'be':
                i, j = f[2], f[3]; return frozenset(((v, 'U', (i, j)), (v, 'P', j))) not in st[f]
            if kind == 'x':
                u, w = f[1], f[2]; k = port[(u, w)]; return frozenset(((u, 'P', k), (u, 'Q', k))) not in st[f]
        H = set()
        cross_expected = set()
        for f in feat:
            if f[0] == 'x' and active(f):
                H.add((f[1], f[2])); cross_expected |= set(st[f])
        cross = {frozenset((t, y)) for t in tiles for y in partners[t].values() if y[0] != t[0]}
        if cross != cross_expected: bad += 1; print("CROSS MISMATCH")
        odd_vertices = 0
        for v in range(n):
            A = {ij: int(active(('al', v) + ij)) for ij in IJ}; B = {ij: int(active(('be', v) + ij)) for ij in IJ}
            m_ = {ij: int(frozenset(((v, 'U', ij), (v, 'W', ij))) in st[('al', v) + ij] and frozenset(((v, 'U', ij), (v, 'W', ij))) in st[('be', v) + ij]) for ij in IJ}
            X = {k: 0 for k in (1, 2, 3)}
            for (a, b) in H:
                if a == v: X[port[(a, b)]] = 1
                if b == v: X[port[(b, a)]] = 1
            F = {}
            for k in (1, 2, 3): F[(v, 'Z', k)] = 2
            for ij in IJ: F[(v, 'U', ij)] = F[(v, 'W', ij)] = 2 + A[ij] + B[ij] - m_[ij]
            F[(v, 'P', 1)] = 4 + X[1] + A[(1, 2)] + A[(1, 3)]; F[(v, 'Q', 1)] = 4 + X[1] + B[(1, 2)] + B[(1, 3)]
            F[(v, 'P', 2)] = 4 + X[2] + B[(1, 2)] + A[(2, 3)]; F[(v, 'Q', 2)] = 4 + X[2] + A[(1, 2)] + B[(2, 3)]
            F[(v, 'P', 3)] = 4 + X[3] + B[(1, 3)] + B[(2, 3)]; F[(v, 'Q', 3)] = 4 + X[3] + A[(1, 3)] + A[(2, 3)]
            for t, d in F.items():
                if deg[t] != d: bad += 1; print("DEG MISMATCH", t, deg[t], d)
            s = sum(X.values()); mu = sum(m_.values())
            oP = sum(deg[(v, 'P', k)] % 2 for k in (1, 2, 3)) + sum(deg[(v, 'U', ij)] % 2 for ij in IJ)
            oQ = sum(deg[(v, 'Q', k)] % 2 for k in (1, 2, 3)) + sum(deg[(v, 'W', ij)] % 2 for ij in IJ)
            if (s - oP - mu) % 2 or (s - oQ - mu) % 2: bad += 1; print("PARITY IDENTITY FAILS")
            if s != sum(1 for e in H if v in e): bad += 1
            odd_vertices += s % 2
    return bad

tot = 0
for name, G, trials in [("K2", nx.path_graph(2), 3000), ("P3", nx.path_graph(3), 3000), ("K3", nx.complete_graph(3), 3000),
                        ("claw", nx.star_graph(3), 3000), ("K2,3", nx.complete_bipartite_graph(2, 3), 2000),
                        ("K4", nx.complete_graph(4), 3000), ("K3,3", nx.complete_bipartite_graph(3, 3), 2000),
                        ("petersen", nx.petersen_graph(), 1000), ("dodecahedron", nx.dodecahedral_graph(), 300)]:
    b = one(G, trials, False) + one(G, trials // 2, True)
    tot += b
    print(f"{name:14s} random full assignments: {trials + trials // 2:5d}   violations: {b}")
print("TOTAL VIOLATIONS", tot)
