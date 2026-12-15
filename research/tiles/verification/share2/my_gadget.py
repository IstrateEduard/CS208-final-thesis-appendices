"""Referee's own builder of J(G), written from the text of Section 1 of tiles_sharing2.md.
Does not import anything from tiles/.

Tiles are tuples (v, kind, idx): kind in 'P','Q','Z' with idx k in 1..3,
kind in 'U','W' with idx (i,j), i<j.
Features are tuples: ('h',v,k), ('z',v,k), ("z'",v,k), ('pu',v,i,j), ('up',v,i,j),
('qw',v,i,j), ('wq',v,i,j), ('al',v,i,j), ('be',v,i,j), ('x',u,v) with u<v.
"""
import itertools

IJ = [(1, 2), (1, 3), (2, 3)]


def default_ports(n, edges):
    """k-th edge at v (neighbours in increasing order) uses port k."""
    nb = {v: [] for v in range(n)}
    for u, v in edges:
        nb[u].append(v); nb[v].append(u)
    port = {}
    for v in range(n):
        assert len(nb[v]) <= 3
        for k, u in enumerate(sorted(nb[v]), 1):
            port[(v, u)] = k
    return port


def random_ports(n, edges, rng):
    """Any injective assignment of the edges at v to ports 1..3 (more general than the note)."""
    nb = {v: [] for v in range(n)}
    for u, v in edges:
        nb[u].append(v); nb[v].append(u)
    port = {}
    for v in range(n):
        ks = rng.sample([1, 2, 3], len(nb[v]))
        for k, u in zip(ks, nb[v]):
            port[(v, u)] = k
    return port


def build(n, edges, port=None):
    """Return dict feature -> list of tiles carrying it (in the order of the text), and tiles dict."""
    edges = [tuple(sorted(e)) for e in edges]
    assert len(set(edges)) == len(edges) and all(u != v for u, v in edges)
    if port is None:
        port = default_ports(n, edges)
    feat = {}
    for v in range(n):
        for k in (1, 2, 3):
            feat[('h', v, k)] = [(v, 'P', k), (v, 'Q', k)]
            feat[('z', v, k)] = [(v, 'P', k), (v, 'Z', k)]
            feat[("z'", v, k)] = [(v, 'Q', k), (v, 'Z', k)]
        for (i, j) in IJ:
            U, W = (v, 'U', (i, j)), (v, 'W', (i, j))
            feat[('pu', v, i, j)] = [(v, 'P', i), U]
            feat[('up', v, i, j)] = [U, (v, 'P', j)]
            feat[('qw', v, i, j)] = [(v, 'Q', i), W]
            feat[('wq', v, i, j)] = [W, (v, 'Q', j)]
            feat[('al', v, i, j)] = [(v, 'P', i), U, W, (v, 'Q', j)]
            feat[('be', v, i, j)] = [U, (v, 'P', j), (v, 'Q', i), W]
    for (u, v) in edges:
        k, m = port[(u, v)], port[(v, u)]
        feat[('x', u, v)] = [(u, 'P', k), (u, 'Q', k), (v, 'P', m), (v, 'Q', m)]
    tiles = {}
    for v in range(n):
        for k in (1, 2, 3):
            for kind in 'PQZ':
                tiles[(v, kind, k)] = set()
        for ij in IJ:
            tiles[(v, 'U', ij)] = set(); tiles[(v, 'W', ij)] = set()
    for f, ts in feat.items():
        assert len(set(ts)) == len(ts)
        for t in ts:
            tiles[t].add(f)
    return feat, tiles, port


def matchings(ts):
    """All perfect matchings of the list ts (as lists of frozenset pairs)."""
    ts = list(ts)
    if not ts:
        yield []
        return
    a = ts[0]
    for i in range(1, len(ts)):
        rest = ts[1:i] + ts[i + 1:]
        for m in matchings(rest):
            yield [frozenset((a, ts[i]))] + m
