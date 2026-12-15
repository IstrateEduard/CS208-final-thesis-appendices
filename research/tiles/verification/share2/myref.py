"""Independent referee + independent construction of J(G), written from the paper text
(FUN 2026, Section 1.1 "Tiles" and Section 5) and from Sections 1 and 4 of tiles_sharing2.md.
Does NOT import anything from tiles/ .

Rules (paper): the player starts on an arbitrary tile.  A move selects a new tile distinct
from the current one.  If the two tiles share one or more non-deleted features, ALL those
common non-deleted features are deleted from both tiles (standard move).  Otherwise it is a
teleport.  Teleport-free solution: only standard moves, and at the end every tile is empty.
"""
import random
from itertools import combinations

PAIRS = [(1, 2), (1, 3), (2, 3)]


def play(tiles, seq):
    """tiles: dict name -> iterable of features. seq: list of tile names (first = start).
    Returns (ok, message, deleted) where deleted[k] = frozenset deleted by move k (0-based)."""
    board = {t: set(fs) for t, fs in tiles.items()}
    deleted = []
    if not seq:
        ok = all(not s for s in board.values())
        return ok, "empty sequence", deleted
    if seq[0] not in board:
        return False, "unknown start tile", deleted
    for k in range(1, len(seq)):
        a, b = seq[k - 1], seq[k]
        if b not in board:
            return False, f"move {k}: unknown tile", deleted
        if a == b:
            return False, f"move {k}: same tile {a}", deleted
        common = board[a] & board[b]
        if not common:
            return False, f"move {k}: teleport {a} -> {b}", deleted
        board[a] -= common
        board[b] -= common
        deleted.append(frozenset(common))
    left = sum(len(s) for s in board.values())
    if left:
        return False, f"{left} feature occurrences remain", deleted
    return True, "ok", deleted


def default_ports(n, edges):
    """Port numbering used by tiles/reduction_share2.py: sorted neighbour order."""
    nb = {v: [] for v in range(n)}
    for u, w in edges:
        nb[u].append(w); nb[w].append(u)
    return {(v, u): k for v in range(n) for k, u in enumerate(sorted(nb[v]), start=1)}


def build_J(n, edges, port=None):
    """J(G) from Section 1 of the note. port[(v,u)] in {1,2,3}, injective at every v."""
    edges = [tuple(sorted(e)) for e in edges]
    assert len(set(edges)) == len(edges) and all(u != w for u, w in edges)
    if port is None:
        port = default_ports(n, edges)
    for v in range(n):
        ks = [port[(a, b)] for (a, b) in port if a == v]
        assert len(ks) == len(set(ks)) and set(ks) <= {1, 2, 3}
    T = {}
    N = {}   # feature -> list of tiles

    def put(f, *tiles):
        assert f not in N
        N[f] = list(tiles)
        for t in tiles:
            T.setdefault(t, set()).add(f)

    for v in range(n):
        for k in (1, 2, 3):
            put(("h", v, k), ("P", v, k), ("Q", v, k))
            put(("z", v, k), ("P", v, k), ("Z", v, k))
            put(("z'", v, k), ("Q", v, k), ("Z", v, k))
        for (i, j) in PAIRS:
            put(("pu", v, i, j), ("P", v, i), ("U", v, i, j))
            put(("up", v, i, j), ("U", v, i, j), ("P", v, j))
            put(("qw", v, i, j), ("Q", v, i), ("W", v, i, j))
            put(("wq", v, i, j), ("W", v, i, j), ("Q", v, j))
            put(("al", v, i, j), ("P", v, i), ("U", v, i, j), ("W", v, i, j), ("Q", v, j))
            put(("be", v, i, j), ("U", v, i, j), ("P", v, j), ("Q", v, i), ("W", v, i, j))
    for (u, w) in edges:
        k, m = port[(u, w)], port[(w, u)]
        put(("x", u, w), ("P", u, k), ("Q", u, k), ("P", w, m), ("Q", w, m))
    return T, N, port


def plan(n, edges, cycle, port):
    """The plan of Section 4.  Returns (labels, lap) where labels: frozenset pair -> set of
    features (L(e)), and lap is the first-lap tile sequence (closed)."""
    edges = [tuple(sorted(e)) for e in edges]
    L = len(cycle)
    assert L == n and len(set(cycle)) == n and n >= 3
    es = set(edges)
    cyc_edges = set()
    for t in range(L):
        e = tuple(sorted((cycle[t], cycle[(t + 1) % L])))
        assert e in es, "not a cycle of G"
        cyc_edges.add(e)
    assert len(cyc_edges) == L
    labels = {}

    def pr(f, X, Y):
        labels.setdefault(frozenset((X, Y)), set()).add(f)

    sel = {}
    a_of, b_of = {}, {}
    for t in range(L):
        v = cycle[t]
        a_of[v] = port[(v, cycle[t - 1])]
        b_of[v] = port[(v, cycle[(t + 1) % L])]
        assert a_of[v] != b_of[v]
        sel[v] = (min(a_of[v], b_of[v]), max(a_of[v], b_of[v]))
    for v in range(n):
        for k in (1, 2, 3):
            pr(("h", v, k), ("P", v, k), ("Q", v, k))
            pr(("z", v, k), ("P", v, k), ("Z", v, k))
            pr(("z'", v, k), ("Q", v, k), ("Z", v, k))
        for (i, j) in PAIRS:
            pr(("pu", v, i, j), ("P", v, i), ("U", v, i, j))
            pr(("up", v, i, j), ("U", v, i, j), ("P", v, j))
            pr(("qw", v, i, j), ("Q", v, i), ("W", v, i, j))
            pr(("wq", v, i, j), ("W", v, i, j), ("Q", v, j))
            if sel[v] == (i, j):
                pr(("al", v, i, j), ("P", v, i), ("W", v, i, j)); pr(("al", v, i, j), ("U", v, i, j), ("Q", v, j))
                pr(("be", v, i, j), ("U", v, i, j), ("Q", v, i)); pr(("be", v, i, j), ("P", v, j), ("W", v, i, j))
            else:
                pr(("al", v, i, j), ("P", v, i), ("U", v, i, j)); pr(("al", v, i, j), ("W", v, i, j), ("Q", v, j))
                pr(("be", v, i, j), ("U", v, i, j), ("P", v, j)); pr(("be", v, i, j), ("Q", v, i), ("W", v, i, j))
    for (u, w) in edges:
        k, m = port[(u, w)], port[(w, u)]
        f = ("x", u, w)
        if (u, w) in cyc_edges:
            pr(f, ("P", u, k), ("P", w, m)); pr(f, ("Q", u, k), ("Q", w, m))
        else:
            pr(f, ("P", u, k), ("Q", u, k)); pr(f, ("P", w, m), ("Q", w, m))
    lap = []
    for t in range(L):
        v = cycle[t]
        i, j = sel[v]
        lap += [("P", v, a_of[v]), ("W", v, i, j), ("P", v, b_of[v])]
    lap.append(lap[0])
    return labels, lap, sel, a_of, b_of


def connected(adj, verts):
    verts = list(verts)
    if not verts:
        return True
    seen = {verts[0]}
    st = [verts[0]]
    while st:
        x = st.pop()
        for y in adj.get(x, ()):
            if y not in seen:
                seen.add(y); st.append(y)
    return all(v in seen for v in verts)


def fleury_random(pairs, start, rng):
    """Random Eulerian circuit: random walk that never takes a bridge of the remaining graph
    unless forced (Fleury with random choices).  Every Eulerian circuit from `start` has
    positive probability.  pairs: iterable of frozenset pairs (simple graph)."""
    adj = {}
    for e in pairs:
        a, b = tuple(e)
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)
    m = len(set(pairs))
    cur = start
    out = [cur]
    for _ in range(m):
        nbrs = list(adj[cur])
        rng.shuffle(nbrs)
        choice = None
        if len(nbrs) == 1:
            choice = nbrs[0]
        else:
            for y in nbrs:
                # is {cur,y} a bridge of the remaining graph?
                adj[cur].discard(y); adj[y].discard(cur)
                seen = {cur}; st = [cur]; found = False
                while st and not found:
                    x = st.pop()
                    for z in adj[x]:
                        if z == y:
                            found = True; break
                        if z not in seen:
                            seen.add(z); st.append(z)
                adj[cur].add(y); adj[y].add(cur)
                if found:
                    choice = y
                    break
            assert choice is not None, "not Eulerian"
        adj[cur].discard(choice); adj[choice].discard(cur)
        cur = choice
        out.append(cur)
    assert cur == start and all(not s for s in adj.values()), "not an Eulerian circuit"
    return out


def splice_random(pairs, start, rng):
    """Second, different random Eulerian-circuit generator: random closed sub-tours spliced in
    at random positions (randomised Hierholzer)."""
    adj = {}
    for e in pairs:
        a, b = tuple(e)
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)
    def tour(s):
        t = [s]; c = s
        while True:
            y = rng.choice(sorted(adj[c], key=repr)) if adj[c] else None
            if y is None:
                break
            adj[c].discard(y); adj[y].discard(c)
            c = y; t.append(c)
        assert c == s
        return t
    circ = tour(start)
    while True:
        pos = [i for i, v in enumerate(circ) if adj[v]]
        if not pos:
            break
        i = rng.choice(pos)
        sub = tour(circ[i])
        circ = circ[:i] + sub + circ[i + 1:]
    assert len(circ) == len(set(pairs)) + 1
    return circ
