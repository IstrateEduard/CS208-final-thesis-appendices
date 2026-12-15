"""Section 4 of tiles_sharing2.md, re-implemented: plan PL, first lap, Eulerian circuit of the rest."""
import random


def ham_cycles(G):
    """All Hamiltonian cycles of G as vertex lists starting at the smallest vertex,
    each undirected cycle listed once.  Plain backtracking."""
    nodes = sorted(G.nodes())
    n = len(nodes)
    if n < 3:
        return []
    s = nodes[0]
    out = []
    path = [s]
    used = {s}

    def rec():
        if len(path) == n:
            if G.has_edge(path[-1], s) and path[1] < path[-1]:
                out.append(list(path))
            return
        for w in sorted(G[path[-1]]):
            if w not in used:
                used.add(w); path.append(w)
                rec()
                path.pop(); used.discard(w)
    rec()
    return out


def is_hamiltonian(G):
    nodes = sorted(G.nodes())
    n = len(nodes)
    if n < 3:
        return False
    s = nodes[0]
    path = [s]; used = {s}

    def rec():
        if len(path) == n:
            return G.has_edge(path[-1], s)
        for w in G[path[-1]]:
            if w not in used:
                used.add(w); path.append(w)
                if rec():
                    return True
                path.pop(); used.discard(w)
        return False
    return rec()


def plan_pairs(G, idx, ports, cyc):
    """Returns (PL as dict pair -> set of feature labels, lap as list of tile indices)."""
    n = len(cyc)
    PL = {}

    def add(v1, t1, v2, t2, f):
        a, b = idx[(v1, t1)], idx[(v2, t2)]
        PL.setdefault((min(a, b), max(a, b)), set()).add(f)

    on_cycle = set()
    ab = {}
    for t in range(n):
        v = cyc[t]; prev = cyc[t - 1]; nxt = cyc[(t + 1) % n]
        ab[v] = (ports[v][prev], ports[v][nxt])
        on_cycle.add(frozenset((v, nxt)))
    for v in G:
        for k in (1, 2, 3):
            add(v, "P%d" % k, v, "Q%d" % k, ("h", v, k))
            add(v, "P%d" % k, v, "Z%d" % k, ("z", v, k))
            add(v, "Q%d" % k, v, "Z%d" % k, ("z'", v, k))
        a, b = ab[v]
        act = (min(a, b), max(a, b))
        for (i, j) in [(1, 2), (1, 3), (2, 3)]:
            U = "U%d%d" % (i, j); W = "W%d%d" % (i, j)
            Pi, Pj, Qi, Qj = "P%d" % i, "P%d" % j, "Q%d" % i, "Q%d" % j
            add(v, Pi, v, U, ("pu", v, i, j)); add(v, U, v, Pj, ("up", v, i, j))
            add(v, Qi, v, W, ("qw", v, i, j)); add(v, W, v, Qj, ("wq", v, i, j))
            al = ("al", v, i, j); be = ("be", v, i, j)
            if (i, j) == act:
                add(v, Pi, v, W, al); add(v, U, v, Qj, al)      # state a
                add(v, U, v, Qi, be); add(v, Pj, v, W, be)      # state a
            else:
                add(v, Pi, v, U, al); add(v, W, v, Qj, al)      # ride
                add(v, U, v, Pj, be); add(v, Qi, v, W, be)      # ride
    for (u, v) in G.edges():
        e = ("x",) + tuple(sorted((u, v), key=str))
        k, m = ports[u][v], ports[v][u]
        if frozenset((u, v)) in on_cycle:
            add(u, "P%d" % k, v, "P%d" % m, e); add(u, "Q%d" % k, v, "Q%d" % m, e)
        else:
            add(u, "P%d" % k, u, "Q%d" % k, e); add(v, "P%d" % m, v, "Q%d" % m, e)
    lap = [idx[(cyc[0], "P%d" % ab[cyc[0]][0])]]
    for t in range(n):
        v = cyc[t]; a, b = ab[v]
        i, j = min(a, b), max(a, b)
        nv = cyc[(t + 1) % n]
        lap.append(idx[(v, "W%d%d" % (i, j))])
        lap.append(idx[(v, "P%d" % b)])
        lap.append(idx[(nv, "P%d" % ab[nv][0])])
    return PL, lap


def euler_circuit(edges, start, rng=None):
    """Hierholzer on an undirected simple graph given as a set of pairs. Returns vertex list
    or None if not every edge is used / not closed."""
    adj = {}
    for (a, b) in edges:
        adj.setdefault(a, []).append(b); adj.setdefault(b, []).append(a)
    if rng:
        for a in adj:
            rng.shuffle(adj[a])
    used = set()
    stack = [start]; out = []
    while stack:
        v = stack[-1]
        while adj.get(v) and (min(v, adj[v][-1]), max(v, adj[v][-1])) in used:
            adj[v].pop()
        if adj.get(v):
            w = adj[v].pop()
            used.add((min(v, w), max(v, w)))
            stack.append(w)
        else:
            out.append(stack.pop())
    if len(used) != len(edges) or out[0] != out[-1]:
        return None
    return out[::-1]


def build_walk(G, idx, ports, cyc, rng=None):
    PL, lap = plan_pairs(G, idx, ports, cyc)
    lap_pairs = [(min(a, b), max(a, b)) for a, b in zip(lap, lap[1:])]
    if len(set(lap_pairs)) != len(lap_pairs) or not set(lap_pairs) <= set(PL):
        return None, "lap pairs not distinct pairs of PL"
    if lap[0] != lap[-1]:
        return None, "lap not closed"
    rest = set(PL) - set(lap_pairs)
    circ = euler_circuit(rest, lap[-1], rng)
    if circ is None:
        return None, "rest has no Eulerian circuit from the lap's end tile"
    return lap + circ[1:], "ok"
