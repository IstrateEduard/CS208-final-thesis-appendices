"""Hamiltonian cycles of small graphs, by exhaustive search."""


def hamiltonian_cycles(vertices, edges):
    """Yield every Hamiltonian cycle of the undirected graph exactly once.

    `edges` is a collection of 2-element frozensets. Each cycle is returned as a frozenset
    of such edges. A cycle and its reverse are the same cycle and are reported once.
    """
    vertices = sorted(vertices)
    if len(vertices) < 3:
        return
    adj = {v: set() for v in vertices}
    for e in edges:
        a, b = tuple(e)
        adj[a].add(b)
        adj[b].add(a)
    start = vertices[0]
    path = [start]
    used = {start}

    def extend():
        cur = path[-1]
        if len(path) == len(vertices):
            # report each cycle once: of the two directions, keep the one whose second
            # vertex is smaller than its last vertex
            if start in adj[cur] and path[1] < path[-1]:
                yield frozenset(frozenset((path[i], path[(i + 1) % len(path)]))
                                for i in range(len(path)))
            return
        for nxt in sorted(adj[cur]):
            if nxt not in used:
                path.append(nxt)
                used.add(nxt)
                yield from extend()
                used.discard(nxt)
                path.pop()

    yield from extend()


def count_hamiltonian_cycles(vertices, edges):
    return sum(1 for _ in hamiltonian_cycles(vertices, edges))
