"""The T-metacell reduction, puzzle-independent part.

Source problem (MIT Hardness Group et al., FUN 2024, Theorem 4.9 and Corollary 5.1):
find a Hamiltonian cycle in a spanning subgraph G of an r x c rectangular grid graph in
which every vertex has degree 2 or 3.

A T-metacell is a square tile with exits on three of its four sides. Every vertex of G is
replaced by one tile. This module decides, for every vertex, which side of its tile is the
closed one, following the argument of Tang (2022) restated in Section 5 of the MIT paper.
"""

SIDES = ('N', 'E', 'S', 'W')
STEP = {'N': (-1, 0), 'E': (0, 1), 'S': (1, 0), 'W': (0, -1)}
OPPOSITE = {'N': 'S', 'E': 'W', 'S': 'N', 'W': 'E'}


def lattice_edges(rows, cols):
    """All edges of the full rows x cols grid graph, as 2-element frozensets of vertices."""
    out = []
    for i in range(rows):
        for j in range(cols):
            if j + 1 < cols:
                out.append(frozenset(((i, j), (i, j + 1))))
            if i + 1 < rows:
                out.append(frozenset(((i, j), (i + 1, j))))
    return out


def degrees(rows, cols, g_edges):
    deg = {(i, j): 0 for i in range(rows) for j in range(cols)}
    for e in g_edges:
        for v in e:
            deg[v] += 1
    return deg


def is_valid_source_graph(rows, cols, g_edges):
    """Every vertex of the grid has degree 2 or 3 in G."""
    return all(d in (2, 3) for d in degrees(rows, cols, g_edges).values())


def closed_sides(rows, cols, g_edges):
    """For each vertex, the side on which its T-metacell has NO exit.

    Let H be the graph of the missing grid edges. Every vertex has degree at most 2 in H,
    so H is a union of paths and cycles; orient each one consistently, so that every vertex
    has at most one incoming and at most one outgoing H-edge. Then:
      * a vertex of degree 3 in G closes its only side without a G-edge;
      * a vertex of degree 2 in G closes the side of its incoming H-edge if it has one,
        and otherwise a side that faces the outside of the board.
    Its remaining spare exit then faces either the outside of the board or the head of
    its outgoing H-edge, and that neighbour is closed on the facing side.
    The function checks this property before returning.
    """
    g_edges = set(g_edges)
    verts = [(i, j) for i in range(rows) for j in range(cols)]

    def nbr(v, side):
        w = (v[0] + STEP[side][0], v[1] + STEP[side][1])
        return w if 0 <= w[0] < rows and 0 <= w[1] < cols else None

    h_adj = {v: [] for v in verts}
    for e in lattice_edges(rows, cols):
        if e not in g_edges:
            a, b = tuple(e)
            h_adj[a].append(b)
            h_adj[b].append(a)
    if any(len(x) > 2 for x in h_adj.values()):
        raise ValueError('some vertex has degree below 2 in G')

    # Orient every path and cycle of H consistently.
    incoming = {}  # vertex -> the tail of its incoming H-edge
    seen_edges = set()

    def walk_from(v):
        prev, cur = None, v
        while True:
            nxts = [w for w in h_adj[cur] if frozenset((cur, w)) not in seen_edges]
            if not nxts:
                return
            nxt = nxts[0]
            seen_edges.add(frozenset((cur, nxt)))
            incoming[nxt] = cur
            prev, cur = cur, nxt

    for v in verts:               # paths first, starting from their ends
        if len(h_adj[v]) == 1:
            walk_from(v)
    for v in verts:               # what is left are cycles
        walk_from(v)

    deg = degrees(rows, cols, g_edges)
    closed = {}
    for v in verts:
        free = [s for s in SIDES if nbr(v, s) is None or frozenset((v, nbr(v, s))) not in g_edges]
        if deg[v] == 3:
            assert len(free) == 1
            closed[v] = free[0]
        elif deg[v] == 2:
            assert len(free) == 2
            toward_tail = [s for s in free if nbr(v, s) is not None and incoming.get(v) == nbr(v, s)]
            outside = [s for s in free if nbr(v, s) is None]
            closed[v] = toward_tail[0] if toward_tail else outside[0]
        else:
            raise ValueError(f'vertex {v} has degree {deg[v]} in G')

    # Safety check: two neighbouring tiles both have an exit on their shared side
    # exactly when G has that edge.
    for v in verts:
        for s in SIDES:
            w = nbr(v, s)
            if w is None:
                continue
            both_open = closed[v] != s and closed[w] != OPPOSITE[s]
            assert both_open == (frozenset((v, w)) in g_edges), (v, s)
    return closed


def all_source_graphs(rows, cols):
    """Every spanning subgraph of the rows x cols grid with all degrees in {2, 3}.

    Edges are decided one at a time in reading order. A branch is abandoned as soon as some
    vertex already has more than 3 edges, or can no longer reach 2 edges."""
    lat = lattice_edges(rows, cols)
    verts = [(i, j) for i in range(rows) for j in range(cols)]
    remaining = {v: 0 for v in verts}     # undecided edges at each vertex
    for e in lat:
        for v in e:
            remaining[v] += 1
    deg = {v: 0 for v in verts}
    chosen = []

    def decide(k):
        if k == len(lat):
            yield frozenset(chosen)
            return
        a, b = tuple(lat[k])
        remaining[a] -= 1
        remaining[b] -= 1
        # leave the edge out
        if deg[a] + remaining[a] >= 2 and deg[b] + remaining[b] >= 2:
            yield from decide(k + 1)
        # put the edge in
        if deg[a] < 3 and deg[b] < 3:
            deg[a] += 1
            deg[b] += 1
            chosen.append(lat[k])
            yield from decide(k + 1)
            chosen.pop()
            deg[a] -= 1
            deg[b] -= 1
        remaining[a] += 1
        remaining[b] += 1

    yield from decide(0)
