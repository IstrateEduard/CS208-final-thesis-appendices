"""Rigorous unsolvability certificate that uses ONLY Facts 1-3 of Section 3 (not Section 6.1).

For a solution, every feature f induces a perfect matching p_f of N(f) (Fact 2), the pair graph P
has N_P(X) = {p_f(X) : f in X} (Fact 3), and P must be connected over the non-empty tiles with at
most two odd-degree tiles (Fact 1).  We enumerate ALL combinations of perfect matchings (generic
code, works for any instance whose features are on 2 or 4 tiles) and count the combinations that
pass these necessary conditions.  Zero survivors => the instance is unsolvable.
Run from the project root:  python3 research/tiles/verification/referee_completeness_partner_enum.py
"""
import os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(HERE))))
import networkx as nx
from tiles.reduction_v2 import build_instance


def survivors(inst):
    """Depth-first enumeration of all combinations of perfect matchings (3 per 4-tile feature).
    Sound pruning only: a tile whose features are all assigned has its final degree in P; if more
    than two such tiles have odd degree the branch is dead (Fact 1).  Returns
    (number of combinations, leaves reached with <= 2 odd tiles, leaves that are also connected)."""
    n = inst.n
    sup = {}
    for i, t in enumerate(inst.tiles):
        for f in t:
            sup.setdefault(f, []).append(i)
    fixed, free = [], []
    for f, s in sorted(sup.items(), key=lambda kv: min(kv[1])):
        if len(s) == 2:
            fixed.append((s[0], s[1]))
        elif len(s) == 4:
            a, b, c, d = s
            free.append(([[(a, b), (c, d)], [(a, c), (b, d)], [(a, d), (b, c)]], s))
        else:
            raise ValueError("feature support not 2 or 4")
    m = len(free)
    adj = [0] * n
    for x, y in fixed:
        adj[x] |= 1 << y; adj[y] |= 1 << x
    last = {}                      # tile -> index of the last free feature that touches it
    for k, (_, s) in enumerate(free):
        for x in s:
            last[x] = k
    done_at = [[] for _ in range(m)]
    for x, k in last.items():
        done_at[k].append(x)
    odd0 = sum(1 for x in range(n) if x not in last and bin(adj[x]).count("1") % 2)
    full = (1 << n) - 1
    res = [0, 0]

    def rec(k, odd):
        if odd > 2:
            return
        if k == m:
            res[0] += 1
            seen = 1; stack = [0]
            while stack:
                x = stack.pop()
                nb = adj[x] & ~seen
                while nb:
                    b = nb & -nb
                    seen |= b; stack.append(b.bit_length() - 1); nb ^= b
            if seen == full:
                res[1] += 1
            return
        opts, s = free[k]
        save = [adj[x] for x in s]
        for o in opts:
            for x, y in o:
                adj[x] |= 1 << y; adj[y] |= 1 << x
            rec(k + 1, odd + sum(bin(adj[x]).count("1") & 1 for x in done_at[k]))
            for x, v in zip(s, save):
                adj[x] = v

    rec(0, odd0)
    return 3 ** m, res[0], res[1]


def bridged10():
    G = nx.Graph()
    for base, hub in ((0, 4), (5, 9)):
        a, b, c, d = base, base + 1, base + 2, base + 3
        G.add_edges_from([(a, c), (a, d), (b, c), (b, d), (c, d), (hub, a), (hub, b)])
    G.add_edge(4, 9)
    return G


def tietze():
    # Tietze's graph: 12 vertices, cubic, non-Hamiltonian (Petersen with one vertex replaced by a triangle)
    P = nx.petersen_graph()
    nb = list(P.neighbors(0))
    P.remove_node(0)
    P.add_edges_from([(10, 11), (11, 12), (10, 12), (10, nb[0]), (11, nb[1]), (12, nb[2])])
    return P


for name, G, ham in (("K4 (Hamiltonian, control)", nx.complete_graph(4), True),
                     ("K_{3,3} (Hamiltonian, control)", nx.complete_bipartite_graph(3, 3), True),
                     ("cube Q3 (Hamiltonian, control)", nx.hypercube_graph(3), True),
                     ("bridged cubic graph, 10 vertices (non-Hamiltonian)", bridged10(), False),
                     ("Petersen graph (non-Hamiltonian)", nx.petersen_graph(), False),
                     ("Tietze graph, 12 vertices (non-Hamiltonian)", tietze(), False)):
    G = nx.convert_node_labels_to_integers(G)
    assert all(d == 3 for _, d in G.degree())
    edges = sorted(tuple(sorted(e)) for e in G.edges())
    inst = build_instance(G.number_of_nodes(), edges)
    t = time.time()
    total, pok, ns = survivors(inst)
    print(f"{name}: n={G.number_of_nodes()} tiles={inst.n} partner maps={total} "
          f"pass parity={pok} pass parity+connectivity={ns} "
          f"=> {'UNSOLVABLE (certificate)' if ns == 0 else 'not excluded'}; expected Hamiltonian={ham}; {time.time()-t:.0f}s", flush=True)
    assert (ns > 0) == ham
