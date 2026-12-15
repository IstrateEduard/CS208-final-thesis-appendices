"""Reduction  HAMILTONIAN CYCLE (max degree 3)  ->  teleport-free TILES.

Given a simple graph G = (V, E) we build this Tiles instance.

  For every vertex v:      two tiles  A_v, B_v   (identical feature sets)
                           two tiles  AL_v, BL_v (identical feature sets, the "leaf" of v)
  Features:
    a_v   on  A_v, B_v                      (private to the pair)
    l_v   on  AL_v, BL_v                    (private to the leaf pair)
    g_v   on  A_v, B_v, AL_v, BL_v          (ties the leaf to v)
    f_e   on  A_u, B_u, A_v, B_v            for every edge e = uv

  So  A_v = B_v = {a_v, g_v} + {f_e : e at v}   and   AL_v = BL_v = {l_v, g_v}.

Claim (proved in research/tiles/tiles_np_complete.md): if G has at least 3
vertices and maximum degree at most 3, the instance can be cleared without
teleports iff G has a Hamiltonian cycle.
"""
from __future__ import annotations

from itertools import permutations

from .game import Instance


def build_instance(n: int, edges) -> Instance:
    edges = [tuple(sorted(e)) for e in edges]
    assert len(set(edges)) == len(edges), "simple graphs only"
    tiles, names = [], []
    for v in range(n):
        core = {("a", v), ("g", v)} | {("f", e) for e in edges if v in e}
        leaf = {("l", v), ("g", v)}
        tiles += [core, set(core), leaf, set(leaf)]
        names += [f"A{v}", f"B{v}", f"AL{v}", f"BL{v}"]
    return Instance(tiles, names)


def idx(kind: str, v: int) -> int:
    return 4 * v + {"A": 0, "B": 1, "AL": 2, "BL": 3}[kind]


def solution_from_cycle(cycle) -> list:
    """The explicit winning walk used in the proof, for a Hamiltonian cycle v1..vn (n >= 3)."""
    v = list(cycle)
    seq = [idx("A", u) for u in v] + [idx("A", v[0])]            # the A-cycle
    seq += [idx("AL", v[0]), idx("BL", v[0]), idx("B", v[0])]    # through the leaf of v1
    for u in v[1:]:
        seq += [idx("B", u), idx("BL", u), idx("AL", u), idx("A", u), idx("B", u)]
    seq += [idx("B", v[0]), idx("A", v[0])]
    return seq


def hamiltonian_cycle(n: int, edges):
    """Brute force. Returns a list of vertices forming a Hamiltonian cycle, or None."""
    if n < 3:
        return None
    adj = [set() for _ in range(n)]
    for u, w in edges:
        adj[u].add(w)
        adj[w].add(u)
    path = [0]
    used = [False] * n
    used[0] = True

    def ext():
        if len(path) == n:
            return 0 in adj[path[-1]]
        for w in adj[path[-1]]:
            if not used[w]:
                used[w] = True
                path.append(w)
                if ext():
                    return True
                path.pop()
                used[w] = False
        return False

    return list(path) if ext() else None


def has_spanning_closed_trail(n: int, edges) -> bool:
    """Brute force: is there a connected spanning subgraph with all degrees even and >= 2?"""
    edges = list(edges)
    m = len(edges)
    for mask in range(1, 1 << m):
        deg = [0] * n
        parent = list(range(n))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for k in range(m):
            if mask >> k & 1:
                u, w = edges[k]
                deg[u] += 1
                deg[w] += 1
                parent[find(u)] = find(w)
        if all(d >= 2 and d % 2 == 0 for d in deg) and len({find(x) for x in range(n)}) == 1:
            return True
    return False
