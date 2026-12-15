"""The main reduction:  SPANNING CLOSED TRAIL / HAMILTONIAN CYCLE  ->  teleport-free TILES.

Given a simple graph G = (V, E) build three tiles per vertex:

    A_v = {a_v, c_v} + {f_e : e at v}
    B_v = {a_v, d_v} + {f_e : e at v}
    C_v = {c_v, d_v}

  a_v is on A_v, B_v only;  c_v on A_v, C_v only;  d_v on B_v, C_v only;
  f_e (e = uv) is on the four tiles A_u, B_u, A_v, B_v.

Every feature is on 2 or 4 tiles, no two tiles are equal as sets, and two tiles
share at most 1 + maxdeg(G) features (4 for cubic graphs).

Claim: for |V| >= 2 the instance can be cleared without teleports iff G has a
spanning closed trail (a connected spanning subgraph with all degrees even).
For maximum degree <= 3 that is exactly a Hamiltonian cycle.
"""
from __future__ import annotations

from .game import Instance


def build_instance(n: int, edges) -> Instance:
    edges = [tuple(sorted(e)) for e in edges]
    assert len(set(edges)) == len(edges) and all(u != w for u, w in edges), "simple graphs only"
    tiles, names = [], []
    for v in range(n):
        fs = {("f", e) for e in edges if v in e}
        tiles += [{("a", v), ("c", v)} | fs, {("a", v), ("d", v)} | fs, {("c", v), ("d", v)}]
        names += [f"A{v}", f"B{v}", f"C{v}"]
    return Instance(tiles, names)


def A(v): return 3 * v
def B(v): return 3 * v + 1
def C(v): return 3 * v + 2


def solution_from_closed_trail(trail) -> list:
    """Explicit winning walk from a spanning closed trail of G.

    `trail` is a list of vertices v_1, v_2, ..., v_k (closed: v_k is adjacent to
    v_1, the edge v_k v_1 is the last edge), every vertex of G appears at least
    once and no edge is repeated.  For a Hamiltonian cycle this is just the cycle.
    """
    t = list(trail)
    first = t[0]
    seq = [A(u) for u in t] + [A(first)]            # Euler circuit of the A-copy
    seq += [C(first), B(first)]                      # cross over through C at the start vertex
    seen = {first}
    for u in t[1:] + [first]:                        # Euler circuit of the B-copy ...
        seq.append(B(u))
        if u not in seen:                            # ... with a detour B -> C -> A -> B at each first visit
            seen.add(u)
            seq += [C(u), A(u), B(u)]
    seq.append(A(first))                             # finally the forced move B -> A at the start vertex
    return seq


def spanning_closed_trail(n: int, edges):
    """Brute force. Returns a closed spanning trail as a vertex list, or None."""
    edges = [tuple(sorted(e)) for e in edges]
    m = len(edges)
    for mask in range(1, 1 << m):
        sub = [edges[k] for k in range(m) if mask >> k & 1]
        deg = [0] * n
        for u, w in sub:
            deg[u] += 1
            deg[w] += 1
        if not all(d >= 2 and d % 2 == 0 for d in deg):
            continue
        # Hierholzer; connectivity is checked by the length of the circuit
        adj = {v: [] for v in range(n)}
        for k, (u, w) in enumerate(sub):
            adj[u].append((w, k))
            adj[w].append((u, k))
        used = [False] * len(sub)
        stack, circuit = [0], []
        while stack:
            v = stack[-1]
            while adj[v] and used[adj[v][-1][1]]:
                adj[v].pop()
            if adj[v]:
                w, k = adj[v].pop()
                used[k] = True
                stack.append(w)
            else:
                circuit.append(stack.pop())
        if len(circuit) == len(sub) + 1:
            return circuit[:-1]
    return None
