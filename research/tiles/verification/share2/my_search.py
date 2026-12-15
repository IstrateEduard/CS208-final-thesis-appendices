"""Referee's own exact search for 'static' solutions of J(G):
an assignment of a perfect matching to every feature such that the graph P of used pairs
is connected on all tiles and has at most two tiles of odd degree (Facts 1-3).

Method A (generic SAT, Glucose4, own encoding; knows nothing about the gadget).
Method B (no SAT): per-gadget exhaustive table + enumeration of all edge subsets H.
Nothing is imported from tiles/.
"""
import itertools
from pysat.solvers import Glucose4
from my_gadget import build, matchings, IJ


# ---------------------------------------------------------------- Hamiltonian cycles (own brute force)
def ham_cycles(n, edges):
    """Set of all Hamiltonian cycles, each as a frozenset of edges (n >= 3)."""
    adj = {v: set() for v in range(n)}
    for u, v in edges:
        adj[u].add(v); adj[v].add(u)
    out = set()
    if n < 3:
        return out
    def rec(path, seen):
        if len(path) == n:
            if path[0] in adj[path[-1]]:
                out.add(frozenset(tuple(sorted((path[i], path[(i + 1) % n]))) for i in range(n)))
            return
        for w in adj[path[-1]]:
            if w not in seen:
                seen.add(w); path.append(w)
                rec(path, seen)
                path.pop(); seen.discard(w)
    rec([0], {0})
    return out


# ---------------------------------------------------------------- Method A
class SatModel:
    def __init__(self, feat, tiles):
        self.feat, self.tiles = feat, tiles
        self.nv = 0
        self.cl = []
        self.svar = {}      # (feature, idx) -> var
        self.match = {}     # feature -> list of matchings
        self.pairs_of = {}  # pair -> list of selector vars (or True if forced)
        forced = set()
        for f, ts in feat.items():
            ms = list(matchings(ts))
            self.match[f] = ms
            if len(ms) == 1:
                for p in ms[0]:
                    forced.add(p)
                continue
            vs = []
            for i, m in enumerate(ms):
                v = self.new(); self.svar[(f, i)] = v; vs.append(v)
                for p in m:
                    self.pairs_of.setdefault(p, []).append(v)
            self.cl.append(vs)
            for a, b in itertools.combinations(vs, 2):
                self.cl.append([-a, -b])
        self.y = {}
        for p in set(self.pairs_of) | forced:
            y = self.new(); self.y[p] = y
            if p in forced:
                self.cl.append([y])
            else:
                us = self.pairs_of[p]
                self.cl.append([-y] + us)
                for u in us:
                    self.cl.append([-u, y])
        at = {t: [] for t in tiles}
        for p, y in self.y.items():
            for t in p:
                at[t].append(y)
        self.odd = {}
        for t in tiles:
            acc = None
            for y in at[t]:
                if acc is None:
                    acc = y
                else:
                    z = self.new()   # z <-> acc xor y
                    self.cl += [[-z, acc, y], [-z, -acc, -y], [z, -acc, y], [z, acc, -y]]
                    acc = z
            assert acc is not None
            self.odd[t] = acc
        self.at_most(list(self.odd.values()), 2)

    def new(self):
        self.nv += 1
        return self.nv

    def at_most(self, lits, k):
        """Own sequential counter: s[i][j] = 'at least j+1 of the first i+1 literals are true'."""
        n = len(lits)
        if n <= k:
            return
        s = [[self.new() for _ in range(k)] for _ in range(n)]
        for i in range(n):
            self.cl.append([-lits[i], s[i][0]])
            if i > 0:
                for j in range(k):
                    self.cl.append([-s[i - 1][j], s[i][j]])
                for j in range(1, k):
                    self.cl.append([-lits[i], -s[i - 1][j - 1], s[i][j]])
                self.cl.append([-lits[i], -s[i - 1][k - 1]])

    def solutions(self, project=None, stats=None):
        """Yield models (pairs, odd tiles, feature->matching) with P connected.
        If project is a list of features, consecutive solutions differ on the ACTIVE/ride pattern
        is not known here; the caller blocks via add()."""
        self.solver = Glucose4(bootstrap_with=self.cl)
        tl = list(self.tiles)
        cuts = 0
        while self.solver.solve():
            model = set(v for v in self.solver.get_model() if v > 0)
            pairs = [p for p, y in self.y.items() if y in model]
            adj = {t: [] for t in tl}
            for p in pairs:
                a, b = tuple(p)
                adj[a].append(b); adj[b].append(a)
            seen = {tl[0]}; st = [tl[0]]
            while st:
                x = st.pop()
                for z in adj[x]:
                    if z not in seen:
                        seen.add(z); st.append(z)
            if len(seen) != len(tl):
                cut = [y for p, y in self.y.items() if len([t for t in p if t in seen]) == 1]
                cuts += 1
                if stats is not None: stats['cuts'] = cuts
                if not cut:
                    return
                self.solver.add_clause(cut)
                continue
            odd = [t for t, v in self.odd.items() if v in model]
            choice = {}
            for (f, i), v in self.svar.items():
                if v in model:
                    choice[f] = self.match[f][i]
            yield pairs, odd, choice
        self.solver.delete()


def sat_feasible(n, edges, port=None, stats=None):
    feat, tiles, port = build(n, edges, port)
    M = SatModel(feat, tiles)
    for sol in M.solutions(stats=stats):
        M.solver.delete()
        return sol
    return None


def active_edges(choice):
    """Edges whose external link does not ride (both tiles of u paired with tiles of v)."""
    H = set()
    for f, m in choice.items():
        if f[0] == 'x':
            if any(len({t[0] for t in p}) == 2 for p in m):
                H.add((f[1], f[2]))
    return frozenset(H)


def sat_all_H(n, edges, port=None, limit=200):
    """Enumerate ALL sets H of active edges that occur in some static solution."""
    feat, tiles, port = build(n, edges, port)
    M = SatModel(feat, tiles)
    found = []
    xs = [f for f in feat if f[0] == 'x']
    ride_var = {}
    for f in xs:
        for i, m in enumerate(M.match[f]):
            if all(len({t[0] for t in p}) == 1 for p in m):
                ride_var[f] = M.svar[(f, i)]
    gen = M.solutions()
    for pairs, odd, choice in gen:
        H = active_edges(choice)
        found.append((H, tuple(sorted(odd, key=repr))))
        # block exactly this ride/active pattern of the external links
        M.solver.add_clause([(-ride_var[f] if (f[1], f[2]) not in H else ride_var[f]) for f in xs] or [])
        if not xs or len(found) >= limit:
            break
    return found


# ---------------------------------------------------------------- Method B
def gadget_table():
    """For X in {0,1}^3: the set of achievable (odd tiles of the gadget) over all 3^6 states of the
    internal links, computed from the definition (distinct partners), with the external links of a
    star K_{1,3}: X_k = 1 is realised by the state P-P/Q-Q of x (state P-Q/Q-P gives the same
    degrees: verified in check2_lemma1.py).  Also checks that the private pairs connect the gadget."""
    edges = [(0, 1), (0, 2), (0, 3)]
    port = {(0, 1): 1, (0, 2): 2, (0, 3): 3, (1, 0): 1, (2, 0): 1, (3, 0): 1}
    feat, tiles, port = build(4, edges, port)
    centre = [t for t in tiles if t[0] == 0]
    private = [f for f in feat if len(feat[f]) == 2 and f[1] == 0]
    # connectivity by private pairs
    adj = {t: set() for t in centre}
    for f in private:
        a, b = feat[f]; adj[a].add(b); adj[b].add(a)
    seen = {centre[0]}; st = [centre[0]]
    while st:
        x = st.pop()
        for z in adj[x]:
            if z not in seen: seen.add(z); st.append(z)
    assert len(seen) == 15, "private pairs do not connect the gadget"
    internal = [('al', 0) + ij for ij in IJ] + [('be', 0) + ij for ij in IJ]
    msI = {f: list(matchings(feat[f])) for f in internal}
    table = {}
    for X in itertools.product([0, 1], repeat=3):
        res = set()
        extp = {}
        for k in (1, 2, 3):
            if X[k - 1]:
                extp[(0, 'P', k)] = (k, 'P', 1); extp[(0, 'Q', k)] = (k, 'Q', 1)
            else:
                extp[(0, 'P', k)] = (0, 'Q', k); extp[(0, 'Q', k)] = (0, 'P', k)
        for combo in itertools.product(range(3), repeat=6):
            partners = {t: set() for t in centre}
            for f in private:
                a, b = feat[f]; partners[a].add(b); partners[b].add(a)
            for f, c in zip(internal, combo):
                for p in msI[f][c]:
                    a, b = tuple(p); partners[a].add(b); partners[b].add(a)
            for t, y in extp.items():
                partners[t].add(y)
            res.add(frozenset(t for t in centre if len(partners[t]) % 2))
        table[X] = res
    return table


_TABLE = None
def struct_feasible(n, edges, port=None, max_m=20):
    """Exact, without SAT. Returns (feasible, min number of odd tiles over connected spanning H or None)."""
    global _TABLE
    if _TABLE is None:
        _TABLE = gadget_table()
    minodd = {X: min(len(s) for s in S) for X, S in _TABLE.items()}
    edges = [tuple(sorted(e)) for e in edges]
    from my_gadget import default_ports
    if port is None:
        port = default_ports(n, edges)
    m = len(edges)
    if m > max_m:
        return None, None
    best = None
    if n == 1:
        return minodd[(0, 0, 0)] <= 2, minodd[(0, 0, 0)]
    for mask in range(1 << m):
        if bin(mask).count('1') < n - 1:
            continue
        par = list(range(n))
        def find(a):
            while par[a] != a:
                par[a] = par[par[a]]; a = par[a]
            return a
        comp = n
        X = [[0, 0, 0] for _ in range(n)]
        for i in range(m):
            if mask >> i & 1:
                u, v = edges[i]
                X[u][port[(u, v)] - 1] = 1; X[v][port[(v, u)] - 1] = 1
                a, b = find(u), find(v)
                if a != b:
                    par[a] = b; comp -= 1
        if comp != 1:
            continue
        tot = sum(minodd[tuple(x)] for x in X)
        if best is None or tot < best:
            best = tot
    return (best is not None and best <= 2), best
