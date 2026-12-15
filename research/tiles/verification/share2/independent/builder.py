"""Independent builder for J(G), written from Section 1 of tiles_sharing2.md only."""
from engine import Inst

IJ = [(1, 2), (1, 3), (2, 3)]


def build(G, ports=None):
    """G: networkx graph, max degree <= 3.
    ports: optional dict ports[v][w] = port (1..3) used at v by the edge vw.
    Default: the k-th neighbour of v in sorted order uses port k.
    Returns (Inst, idx) where idx[(v, 'P1')] etc. is the tile index, plus info."""
    if ports is None:
        ports = {v: {w: k + 1 for k, w in enumerate(sorted(G[v]))} for v in G}
    for v in G:
        assert len(set(ports[v].values())) == len(ports[v]) == G.degree(v) <= 3
        assert set(ports[v].values()) <= {1, 2, 3}
    tiles = {}

    def add(v, t, f):
        tiles.setdefault((v, t), set()).add(f)

    for v in G:
        for k in (1, 2, 3):
            add(v, "P%d" % k, ("h", v, k)); add(v, "Q%d" % k, ("h", v, k))
            add(v, "P%d" % k, ("z", v, k)); add(v, "Z%d" % k, ("z", v, k))
            add(v, "Q%d" % k, ("z'", v, k)); add(v, "Z%d" % k, ("z'", v, k))
        for (i, j) in IJ:
            U = "U%d%d" % (i, j); W = "W%d%d" % (i, j)
            Pi, Pj, Qi, Qj = "P%d" % i, "P%d" % j, "Q%d" % i, "Q%d" % j
            add(v, Pi, ("pu", v, i, j)); add(v, U, ("pu", v, i, j))
            add(v, U, ("up", v, i, j)); add(v, Pj, ("up", v, i, j))
            add(v, Qi, ("qw", v, i, j)); add(v, W, ("qw", v, i, j))
            add(v, W, ("wq", v, i, j)); add(v, Qj, ("wq", v, i, j))
            for t in (Pi, U, W, Qj):
                add(v, t, ("al", v, i, j))
            for t in (U, Pj, Qi, W):
                add(v, t, ("be", v, i, j))
    for (u, v) in G.edges():
        k, m = ports[u][v], ports[v][u]
        e = ("x",) + tuple(sorted((u, v), key=str))
        add(u, "P%d" % k, e); add(u, "Q%d" % k, e)
        add(v, "P%d" % m, e); add(v, "Q%d" % m, e)
    order = []
    for v in G:
        for t in ["P1", "P2", "P3", "Q1", "Q2", "Q3", "Z1", "Z2", "Z3",
                  "U12", "U13", "U23", "W12", "W13", "W23"]:
            order.append((v, t))
    assert set(order) == set(tiles)
    inst = Inst([tiles[k] for k in order], names=["%s(%s)" % (t, v) for (v, t) in order])
    idx = {k: i for i, k in enumerate(order)}
    return inst, idx, ports
