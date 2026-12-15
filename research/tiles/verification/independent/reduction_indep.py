"""Independent builder for I(G) (Section 5 of the note) and brute-force graph
tests.  Written from the note's text only."""
import itertools


def build(nodes, edges):
    """Return (tiles, names).  tiles[i] is a frozenset of features, names[i]
    is ('A', v) / ('B', v) / ('C', v).  Order: A_v, B_v, C_v for each v."""
    nodes = list(nodes)
    edges = [tuple(sorted(e)) for e in edges]
    tiles, names = [], []
    for v in nodes:
        inc = [("f", e) for e in edges if v in e]
        tiles.append(frozenset([("a", v), ("c", v)] + inc)); names.append(("A", v))
        tiles.append(frozenset([("a", v), ("d", v)] + inc)); names.append(("B", v))
        tiles.append(frozenset([("c", v), ("d", v)])); names.append(("C", v))
    return tiles, names


def _connected_spanning(nodes, H):
    nodes = list(nodes)
    adj = {v: set() for v in nodes}
    for u, v in H:
        adj[u].add(v); adj[v].add(u)
    seen = {nodes[0]}
    stack = [nodes[0]]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y); stack.append(y)
    return len(seen) == len(nodes)


def even_connected_spanning_subgraphs(nodes, edges):
    """All edge subsets H with (V,H) connected and every degree even."""
    nodes = list(nodes)
    edges = list(edges)
    out = []
    for r in range(len(edges) + 1):
        for H in itertools.combinations(edges, r):
            deg = {v: 0 for v in nodes}
            for u, v in H:
                deg[u] += 1; deg[v] += 1
            if any(d % 2 for d in deg.values()):
                continue
            if _connected_spanning(nodes, H):
                out.append(H)
    return out


def has_spanning_closed_trail_subsets(nodes, edges):
    nodes = list(nodes)
    edges = list(edges)
    for r in range(len(edges) + 1):
        for H in itertools.combinations(edges, r):
            deg = {v: 0 for v in nodes}
            for u, v in H:
                deg[u] += 1; deg[v] += 1
            if any(d % 2 for d in deg.values()):
                continue
            if _connected_spanning(nodes, H):
                return True
    return False


def spanning_closed_trail_dfs(nodes, edges):
    """Second, definition-level test: DFS over trails (no edge twice) from a
    fixed start; succeed when back at start having visited every vertex.
    Returns the vertex sequence v_1..v_k (closing edge v_k -> v_1 implied) or
    None.  For a single vertex the trivial trail is returned."""
    nodes = list(nodes)
    edges = [tuple(sorted(e)) for e in edges]
    if len(nodes) == 1:
        return [nodes[0]]
    adj = {v: [] for v in nodes}
    for i, (u, v) in enumerate(edges):
        adj[u].append((v, i)); adj[v].append((u, i))
    start = nodes[0]
    used = [False] * len(edges)
    path = [start]

    def rec(x, visited):
        if x == start and len(path) > 1 and len(visited) == len(nodes):
            return True
        for y, i in adj[x]:
            if not used[i]:
                used[i] = True
                path.append(y)
                if rec(y, visited | {y}):
                    return True
                path.pop()
                used[i] = False
        return False

    if rec(start, frozenset([start])):
        return path[:-1]
    return None


def has_hamiltonian_cycle(nodes, edges):
    nodes = list(nodes)
    n = len(nodes)
    if n < 3:
        return False
    es = set(frozenset(e) for e in edges)
    first = nodes[0]
    for perm in itertools.permutations(nodes[1:]):
        cyc = [first] + list(perm)
        if all(frozenset((cyc[i], cyc[(i + 1) % n])) in es for i in range(n)):
            return True
    return False


def euler_circuit(nodes, H):
    """Vertex sequence v_1..v_k of an Eulerian circuit of (V,H) (Hierholzer).
    H must be connected spanning with even degrees and non-empty."""
    adj = {v: [] for v in nodes}
    for i, (u, v) in enumerate(H):
        adj[u].append((v, i)); adj[v].append((u, i))
    used = [False] * len(H)
    start = list(nodes)[0]
    stack = [start]
    circ = []
    while stack:
        x = stack[-1]
        while adj[x] and used[adj[x][-1][1]]:
            adj[x].pop()
        if adj[x]:
            y, i = adj[x].pop()
            used[i] = True
            stack.append(y)
        else:
            circ.append(stack.pop())
    assert all(used) and circ[0] == circ[-1]
    return circ[:-1]


def walk_from_trail(nodes, names, trail):
    """The explicit walk of Section 6.2 of the note, as tile indices.
    trail = [v_1, ..., v_k] (closed, edge v_k v_1 implied)."""
    idx = {nm: i for i, nm in enumerate(names)}
    A = lambda v: idx[("A", v)]
    B = lambda v: idx[("B", v)]
    C = lambda v: idx[("C", v)]
    v1 = trail[0]
    k = len(trail)
    seq = [A(v) for v in trail] + [A(v1)]          # A-round
    seq += [C(v1), B(v1)]                          # crossing
    done = {v1}
    for j in range(1, k + 1):                      # B-round with detours
        w = trail[j % k]
        seq.append(B(w))
        if w not in done:
            done.add(w)
            seq += [C(w), A(w), B(w)]
    seq.append(A(v1))                              # last move
    return seq
