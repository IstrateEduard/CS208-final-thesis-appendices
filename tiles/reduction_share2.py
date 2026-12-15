"""Sharing-number-2 reduction:  HAMILTONIAN CYCLE (max degree 3)  ->  teleport-free TILES.

Every vertex v of G gets the same 15-tile gadget with three "ports" k = 1, 2, 3
(port k is used by the k-th edge at v, in sorted neighbour order; unused ports
simply carry no edge feature):

    tiles   P_k, Q_k, Z_k              for k = 1, 2, 3
            U_ij, W_ij                 for ij = 12, 13, 23

    features on exactly two tiles ("private", they force a move):
        h_k   on P_k, Q_k
        z_k   on P_k, Z_k          z'_k  on Q_k, Z_k
        pu_ij on P_i, U_ij         up_ij on U_ij, P_j
        qw_ij on Q_i, W_ij         wq_ij on W_ij, Q_j
    features on exactly four tiles ("links"):
        al_ij on P_i, U_ij, W_ij, Q_j      (hosted by the forced pairs P_i U_ij and W_ij Q_j)
        be_ij on U_ij, P_j, Q_i, W_ij      (hosted by the forced pairs U_ij P_j and Q_i W_ij)
        x_e   on P_k(u), Q_k(u), P_m(v), Q_m(v)   for an edge e = uv using port k at u, port m at v

Any two tiles share at most 2 features.
"""
from __future__ import annotations

from .game import Instance

PAIRS = [(1, 2), (1, 3), (2, 3)]


def ports(n, edges):
    """port[(v, u)] = index (1..3) of the edge vu at v."""
    nbrs = {v: [] for v in range(n)}
    for u, w in edges:
        nbrs[u].append(w)
        nbrs[w].append(u)
    port = {}
    for v in range(n):
        assert len(nbrs[v]) <= 3, "maximum degree 3 only"
        for k, u in enumerate(sorted(nbrs[v]), start=1):
            port[(v, u)] = k
    return port


def build(n: int, edges):
    """Returns (Instance, index) where index maps a tile name tuple to its position."""
    edges = [tuple(sorted(e)) for e in edges]
    assert len(set(edges)) == len(edges) and all(u != w for u, w in edges), "simple graphs only"
    port = ports(n, edges)
    content = {}

    def add(tile, feat):
        content.setdefault(tile, set()).add(feat)

    for v in range(n):
        for k in (1, 2, 3):
            P, Q, Z = ("P", v, k), ("Q", v, k), ("Z", v, k)
            add(P, ("h", v, k)); add(Q, ("h", v, k))
            add(P, ("z", v, k)); add(Z, ("z", v, k))
            add(Q, ("z'", v, k)); add(Z, ("z'", v, k))
        for (i, j) in PAIRS:
            Pi, Pj, Qi, Qj = ("P", v, i), ("P", v, j), ("Q", v, i), ("Q", v, j)
            U, W = ("U", v, i, j), ("W", v, i, j)
            add(Pi, ("pu", v, i, j)); add(U, ("pu", v, i, j))
            add(U, ("up", v, i, j)); add(Pj, ("up", v, i, j))
            add(Qi, ("qw", v, i, j)); add(W, ("qw", v, i, j))
            add(W, ("wq", v, i, j)); add(Qj, ("wq", v, i, j))
            for t in (Pi, U, W, Qj):
                add(t, ("al", v, i, j))
            for t in (U, Pj, Qi, W):
                add(t, ("be", v, i, j))
    for (u, w) in edges:
        k, m = port[(u, w)], port[(w, u)]
        for t in (("P", u, k), ("Q", u, k), ("P", w, m), ("Q", w, m)):
            add(t, ("x", u, w))
    names = sorted(content, key=lambda t: (t[1], t[0], t[2:]))
    index = {t: i for i, t in enumerate(names)}
    inst = Instance([content[t] for t in names], ["".join(map(str, t[:1])) + "_" + ".".join(map(str, t[1:])) for t in names])
    return inst, index


def planned_edges(n, edges, cycle):
    """The set of tile pairs used by the intended solution for a Hamiltonian cycle,
    and the 'first lap' walk.  Returns (first_lap_tiles, all_pairs)."""
    edges = [tuple(sorted(e)) for e in edges]
    port = ports(n, edges)
    cyc = list(cycle)
    L = len(cyc)
    pairs = set()

    def E(a, b):
        pairs.add(frozenset((a, b)))

    cyc_edges = {tuple(sorted((cyc[t], cyc[(t + 1) % L]))) for t in range(L)}
    for v in range(n):
        for k in (1, 2, 3):
            E(("P", v, k), ("Q", v, k)); E(("P", v, k), ("Z", v, k)); E(("Q", v, k), ("Z", v, k))
        for (i, j) in PAIRS:
            E(("P", v, i), ("U", v, i, j)); E(("U", v, i, j), ("P", v, j))
            E(("Q", v, i), ("W", v, i, j)); E(("W", v, i, j), ("Q", v, j))
    lap = []
    for t in range(L):
        v, prev, nxt = cyc[t], cyc[t - 1], cyc[(t + 1) % L]
        a, b = port[(v, prev)], port[(v, nxt)]          # in-port, out-port
        i, j = min(a, b), max(a, b)
        # selected internal links of the pair {i, j}: al_ij via {P_i W_ij, U_ij Q_j}, be_ij via {U_ij Q_i, P_j W_ij}
        E(("P", v, i), ("W", v, i, j)); E(("U", v, i, j), ("Q", v, j))
        E(("U", v, i, j), ("Q", v, i)); E(("P", v, j), ("W", v, i, j))
        # external rungs along the cycle edge v -> nxt (straight: P-P and Q-Q)
        c = port[(nxt, v)]
        E(("P", v, b), ("P", nxt, c)); E(("Q", v, b), ("Q", nxt, c))
        lap += [("P", v, a), ("W", v, i, j), ("P", v, b)]
    lap.append(lap[0])
    return lap, pairs


def solution_from_cycle(n, edges, cycle, index, rng=None):
    """First lap P_in -> W -> P_out through every gadget, then ANY Eulerian circuit of the
    remaining planned pairs (Hierholzer; neighbour order shuffled if rng is given)."""
    lap, pairs = planned_edges(n, edges, cycle)
    used = {frozenset((lap[t], lap[t + 1])) for t in range(len(lap) - 1)}
    assert len(used) == len(lap) - 1 and used <= pairs
    rest = pairs - used
    adj = {}
    for e in rest:
        a, b = tuple(e)
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)
    if rng is not None:
        for a in adj:
            rng.shuffle(adj[a])
    done = set()
    stack, circuit = [lap[-1]], []
    while stack:
        v = stack[-1]
        while adj.get(v) and frozenset((v, adj[v][-1])) in done:
            adj[v].pop()
        if adj.get(v):
            w = adj[v].pop()
            done.add(frozenset((v, w)))
            stack.append(w)
        else:
            circuit.append(stack.pop())
    circuit.reverse()
    assert len(circuit) == len(rest) + 1, "remaining pairs are not connected / Eulerian"
    return [index[t] for t in lap + circuit[1:]]
