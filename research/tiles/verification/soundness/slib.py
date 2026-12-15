"""Referee (soundness lens) helper library. Independent of tiles/reduction_v2.py:
own instance builder, own referee, own spanning-closed-trail test, driver for the C solver tsolve."""
import itertools, os, subprocess
HERE = os.path.dirname(os.path.abspath(__file__))

def build(n, edges):
    """I(G): tiles indexed 3v (A_v), 3v+1 (B_v), 3v+2 (C_v). Features are integers.
    a_v = 3v, c_v = 3v+1, d_v = 3v+2, f_e = 3n + index(e)."""
    edges = [tuple(sorted(e)) for e in edges]
    assert len(set(edges)) == len(edges) and all(u != v for u, v in edges)
    tiles = []
    for v in range(n):
        fs = [3 * n + k for k, e in enumerate(edges) if v in e]
        tiles.append(sorted([3 * v, 3 * v + 1] + fs))      # A_v = {a_v, c_v} + f
        tiles.append(sorted([3 * v, 3 * v + 2] + fs))      # B_v = {a_v, d_v} + f
        tiles.append([3 * v + 1, 3 * v + 2])               # C_v = {c_v, d_v}
    return tiles

def referee(tiles, seq):
    """Own referee: True iff seq is a teleport-free solution."""
    live = [set(t) for t in tiles]
    if not seq:
        return not any(live)
    for x, y in zip(seq, seq[1:]):
        if x == y:
            return False
        c = live[x] & live[y]
        if not c:
            return False
        live[x] -= c
        live[y] -= c
    return not any(live)

def csolve(tiles, prune=1, maxstates=0, timeout=None, binary="tsolve"):
    """Returns (seq or None, states). Raises on limit."""
    inp = f"{len(tiles)}\n" + "\n".join(f"{len(t)} " + " ".join(map(str, t)) for t in tiles) + "\n"
    r = subprocess.run([os.path.join(HERE, binary), str(prune), str(maxstates)], input=inp,
                       capture_output=True, text=True, timeout=timeout)
    lines = r.stdout.strip().split("\n")
    states = int(lines[-1].split("=")[1])
    if lines[0].startswith("SOLVABLE"):
        seq = list(map(int, lines[0].split()[1:]))
        assert referee(tiles, seq), "C solver returned an invalid walk"
        return seq, states
    if lines[0] == "UNSOLVABLE":
        return None, states
    raise RuntimeError("limit " + r.stdout)

def has_spanning_closed_trail(n, edges):
    """Brute force over edge subsets: connected, spanning, all degrees even and >= 2 (n >= 2)."""
    edges = list(edges)
    m = len(edges)
    for mask in range(1, 1 << m):
        deg = [0] * n
        par = list(range(n))
        def find(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x
        for k in range(m):
            if mask >> k & 1:
                u, v = edges[k]
                deg[u] += 1; deg[v] += 1
                par[find(u)] = find(v)
        if all(d >= 2 and d % 2 == 0 for d in deg) and len({find(x) for x in range(n)}) == 1:
            return [edges[k] for k in range(m) if mask >> k & 1]
    return None

def check_61_claims(n, edges, seq):
    """Given a winning walk, recompute P and partner maps and test every claim of Section 6.1.
    Returns the active edge set H. Raises AssertionError naming the failed claim."""
    edges = [tuple(sorted(e)) for e in edges]
    tiles = build(n, edges)
    live = [set(t) for t in tiles]
    P = set(); partner = {}
    for x, y in zip(seq, seq[1:]):
        c = live[x] & live[y]
        assert c and x != y
        assert frozenset((x, y)) not in P, "Fact 1 violated"
        P.add(frozenset((x, y)))
        for f in c:
            partner[(f, x)] = y; partner[(f, y)] = x
        live[x] -= c; live[y] -= c
    assert not any(live)
    A = lambda v: 3 * v; B = lambda v: 3 * v + 1; C = lambda v: 3 * v + 2
    nb = {t: set() for t in range(3 * n)}
    for e in P:
        x, y = tuple(e); nb[x].add(y); nb[y].add(x)
    # Fact 3
    for t in range(3 * n):
        assert nb[t] == {partner[(f, t)] for f in tiles[t]}, "Fact 3 violated"
    H = []
    for k, (u, v) in enumerate(edges):
        f = 3 * n + k
        pu = partner[(f, A(u))]
        if pu == B(u):
            assert partner[(f, A(v))] == B(v), "dichotomy violated"
        else:
            assert pu in (A(v), B(v)) and partner[(f, B(u))] in (A(v), B(v)) and partner[(f, B(u))] != pu, "dichotomy violated"
            H.append((u, v))
    s = [sum(1 for e in H if v in e) for v in range(n)]
    for v in range(n):
        assert {B(v), C(v)} <= nb[A(v)] and {A(v), C(v)} <= nb[B(v)], "forced edges"
        assert len(nb[A(v)]) == 2 + s[v] == len(nb[B(v)]), "degree formula"
        assert nb[C(v)] == {A(v), B(v)}, "deg C"
        assert s[v] % 2 == 0 and s[v] >= 2, "s_v even >= 2"
    par = list(range(n))
    def find(x):
        while par[x] != x:
            x = par[x]
        return x
    for u, v in H:
        par[find(u)] = find(v)
    assert len({find(x) for x in range(n)}) == 1, "H connected"
    return H
