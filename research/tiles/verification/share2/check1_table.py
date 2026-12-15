"""Check 1: the table 'Pairs of tiles with a common feature' of Section 1, for many G and port numberings."""
import itertools, random, sys
import networkx as nx
from my_gadget import build, IJ, random_ports


def expected_common(t1, t2, edges, port):
    """Common features according to the TABLE (coded row by row from the note)."""
    (v1, a, x), (v2, b, y) = t1, t2
    out = set()
    if v1 != v2:
        # last row: a tile of port k of u and a tile of port m of v (P or Q each), e = uv using these ports
        e = tuple(sorted((v1, v2)))
        if e in edges and a in 'PQ' and b in 'PQ' and port[(v1, v2)] == x and port[(v2, v1)] == y:
            out.add(('x',) + e)
        return out
    v = v1
    used = {port[(v, u)]: tuple(sorted((v, u))) for (w, u) in port if w == v}
    kinds = {a: x, b: y}
    def has(k1, i1, k2, i2):
        return (a == k1 and x == i1 and b == k2 and y == i2) or (b == k1 and y == i1 and a == k2 and x == i2)
    for k in (1, 2, 3):
        if has('P', k, 'Q', k):
            out.add(('h', v, k))
            if k in used: out.add(('x',) + used[k])
        if has('P', k, 'Z', k): out.add(('z', v, k))
        if has('Q', k, 'Z', k): out.add(("z'", v, k))
    for (i, j) in IJ:
        ij = (i, j)
        if has('P', i, 'U', ij): out |= {('pu', v, i, j), ('al', v, i, j)}
        if has('U', ij, 'P', j): out |= {('up', v, i, j), ('be', v, i, j)}
        if has('Q', i, 'W', ij): out |= {('qw', v, i, j), ('be', v, i, j)}
        if has('W', ij, 'Q', j): out |= {('wq', v, i, j), ('al', v, i, j)}
        if has('U', ij, 'W', ij): out |= {('al', v, i, j), ('be', v, i, j)}
        if has('P', i, 'W', ij) or has('P', i, 'Q', j) or has('U', ij, 'Q', j): out.add(('al', v, i, j))
        if has('U', ij, 'Q', i) or has('P', j, 'W', ij) or has('P', j, 'Q', i): out.add(('be', v, i, j))
    return out


def check(name, G, rng, trials=3):
    G = nx.convert_node_labels_to_integers(G)
    n = G.number_of_nodes()
    edges = sorted(tuple(sorted(e)) for e in G.edges())
    res = []
    for t in range(trials):
        port = None if t == 0 else random_ports(n, edges, rng)
        feat, tiles, port = build(n, edges, port)
        bad = 0
        share = 0
        for t1, t2 in itertools.combinations(sorted(tiles, key=repr), 2):
            got = tiles[t1] & tiles[t2]
            exp = expected_common(t1, t2, set(edges), port)
            share = max(share, len(got))
            if got != exp:
                bad += 1
                if bad < 5: print("  MISMATCH", t1, t2, got, exp)
        mult = sorted(set(len(ts) for ts in feat.values()))
        sizes = {}
        for t, fs in tiles.items():
            sizes.setdefault(t[1], set()).add(len(fs))
        deg = dict(G.degree())
        ok_sizes = all(len(tiles[(v, 'Z', k)]) == 2 for v in range(n) for k in (1, 2, 3)) and \
            all(len(tiles[(v, c, ij)]) == 4 for v in range(n) for c in 'UW' for ij in IJ) and \
            all(len(tiles[(v, c, k)]) == 6 + (k in [port[(v, u)] for u in G[v]]) for v in range(n) for c in 'PQ' for k in (1, 2, 3))
        distinct = len(set(frozenset(fs) for fs in tiles.values())) == len(tiles)
        res.append((bad, share, mult, ok_sizes, distinct))
        assert len(tiles) == 15 * n
    print(f"{name:22s} n={n:2d} m={len(edges):2d} tiles={15*n:4d} pair-mismatches={[r[0] for r in res]} share={sorted(set(r[1] for r in res))} "
          f"feature-mult={res[0][2]} sizes_ok={all(r[3] for r in res)} tiles_distinct={all(r[4] for r in res)} "
          f"sizes={ {k: sorted(v) for k, v in sorted(sizes.items())} }")
    return sum(r[0] for r in res) == 0 and all(r[1] == 2 for r in res) and all(r[3] for r in res)


rng = random.Random(1)
graphs = {
    "single vertex K1": nx.empty_graph(1), "K2": nx.path_graph(2), "path P3": nx.path_graph(3), "triangle K3": nx.complete_graph(3),
    "claw K1,3": nx.star_graph(3), "C4": nx.cycle_graph(4), "K4 (cubic)": nx.complete_graph(4), "K2,3": nx.complete_bipartite_graph(2, 3),
    "K3,3 (cubic)": nx.complete_bipartite_graph(3, 3), "prism (cubic)": nx.circular_ladder_graph(3),
    "Petersen (cubic)": nx.petersen_graph(), "cube (cubic)": nx.cubical_graph(), "path P6": nx.path_graph(6),
    "2 disjoint triangles": nx.disjoint_union(nx.complete_graph(3), nx.complete_graph(3)),
    "dodecahedron (cubic)": nx.dodecahedral_graph(),
}
allok = True
for name, G in graphs.items():
    allok &= check(name, G, rng)
print("ALL OK" if allok else "SOME FAILED")
