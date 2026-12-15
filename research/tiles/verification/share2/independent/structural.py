"""Independent exact test of the NECESSARY conditions of Facts 1-3 (tiles_np_complete.md):
  - every feature f gets a perfect matching p_f of the tiles that carry it;
  - P = set of all pairs {X, p_f(X)};
  - at most two tiles have odd degree in P;
  - P is connected and touches every non-empty tile.
Generic for any instance in which every feature is on an even number of tiles (2, 4 or 6 here).
Method: SAT (python-sat) with lazily added connectivity cuts. Nothing gadget-specific is assumed.
"""
import itertools
from pysat.solvers import Cadical153, Glucose4
from pysat.card import CardEnc, EncType


def matchings(items):
    items = list(items)
    if not items:
        yield []
        return
    a = items[0]
    for k in range(1, len(items)):
        b = items[k]
        rest = items[1:k] + items[k + 1:]
        for m in matchings(rest):
            yield [(a, b)] + m


class Model:
    def __init__(self, inst):
        self.inst = inst
        self.nv = 0
        self.clauses = []
        n = inst.n
        carriers = {}
        for i, t in enumerate(inst.tiles):
            for f in t:
                carriers.setdefault(f, []).append(i)
        self.ok = all(len(c) % 2 == 0 for c in carriers.values())
        self.carriers = carriers
        self.state_vars = {}     # f -> list of (var, matching)
        pair_support = {}        # (x,y) -> list of state vars whose matching contains the pair
        for f, c in sorted(carriers.items(), key=lambda kv: str(kv[0])):
            if len(c) % 2:
                continue
            ms = list(matchings(sorted(c)))
            vs = []
            for m in ms:
                v = self.new()
                vs.append((v, m))
                for (x, y) in m:
                    pair_support.setdefault((min(x, y), max(x, y)), []).append(v)
            self.state_vars[f] = vs
            self.clauses.append([v for v, _ in vs])
            for (a, _), (b, _) in itertools.combinations(vs, 2):
                self.clauses.append([-a, -b])
        self.pair_var = {}
        for pr, sup in pair_support.items():
            e = self.new()
            self.pair_var[pr] = e
            self.clauses.append([-e] + sup)
            for s in sup:
                self.clauses.append([-s, e])
        # odd_T = XOR of pair vars at T
        inc = {i: [] for i in range(n)}
        for (x, y), e in self.pair_var.items():
            inc[x].append(e); inc[y].append(e)
        self.inc = inc
        odd = []
        for i in range(n):
            if not inc[i]:
                continue
            acc = inc[i][0]
            for e in inc[i][1:]:
                acc = self.xor(acc, e)
            odd.append(acc)
        self.odd = odd
        if len(odd) > 2:
            cnf = CardEnc.atmost(lits=odd, bound=2, top_id=self.nv, encoding=EncType.seqcounter)
            self.nv = max(self.nv, cnf.nv)
            self.clauses.extend(cnf.clauses)

    def new(self):
        self.nv += 1
        return self.nv

    def xor(self, a, b):
        c = self.new()
        self.clauses += [[-a, -b, -c], [a, b, -c], [a, -b, c], [-a, b, c]]
        return c

    def solve(self, max_iter=100000, forbid=None):
        """Returns (feasible, assignment or None, n_cuts). assignment: f -> matching."""
        inst = self.inst
        if not self.ok:
            return False, None, 0
        nonempty = [i for i in range(inst.n) if inst.masks[i]]
        if not nonempty:
            return True, {}, 0
        s = Cadical153(bootstrap_with=self.clauses)
        if forbid:
            for cl in forbid:
                s.add_clause(cl)
        cuts = 0
        try:
            while True:
                if not s.solve():
                    return False, None, cuts
                model = set(l for l in s.get_model() if l > 0)
                adj = {i: [] for i in range(inst.n)}
                for (x, y), e in self.pair_var.items():
                    if e in model:
                        adj[x].append(y); adj[y].append(x)
                # component of nonempty[0]
                seen = {nonempty[0]}
                st = [nonempty[0]]
                while st:
                    x = st.pop()
                    for y in adj[x]:
                        if y not in seen:
                            seen.add(y); st.append(y)
                if all(i in seen for i in nonempty):
                    asg = {}
                    for f, vs in self.state_vars.items():
                        ch = [m for v, m in vs if v in model]
                        assert len(ch) == 1
                        asg[f] = ch[0]
                    return True, asg, cuts
                cut = [e for (x, y), e in self.pair_var.items() if (x in seen) != (y in seen)]
                s.add_clause(cut)   # empty cut => UNSAT, correct
                cuts += 1
                if cuts > max_iter:
                    raise RuntimeError("too many cuts")
        finally:
            s.delete()


def check_assignment(inst, asg):
    """Independent re-check of an assignment (no SAT): returns (ok, n_odd, connected)."""
    pairs = set()
    for f, m in asg.items():
        cs = sorted(i for i, t in enumerate(inst.tiles) if f in t)
        assert sorted(x for p in m for x in p) == cs
        for (x, y) in m:
            pairs.add((min(x, y), max(x, y)))
    assert set(asg) == set(inst.feats)
    deg = [0] * inst.n
    adj = {i: [] for i in range(inst.n)}
    for (x, y) in pairs:
        deg[x] += 1; deg[y] += 1
        adj[x].append(y); adj[y].append(x)
    n_odd = sum(d % 2 for d in deg)
    nonempty = [i for i in range(inst.n) if inst.masks[i]]
    seen = {nonempty[0]}; st = [nonempty[0]]
    while st:
        x = st.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y); st.append(y)
    conn = all(i in seen for i in nonempty)
    return (n_odd <= 2 and conn), n_odd, conn


def feasible(inst):
    m = Model(inst)
    ok, asg, cuts = m.solve()
    if ok:
        c = check_assignment(inst, asg)
        assert c[0], c
    return ok, asg, cuts


def enumerate_exhaustive(inst, limit=None):
    """Plain exhaustive enumeration of all partner structures (no SAT); for cross-checking
    the SAT model on small instances. Returns number of structures passing the test."""
    carriers = {}
    for i, t in enumerate(inst.tiles):
        for f in t:
            carriers.setdefault(f, []).append(i)
    if any(len(c) % 2 for c in carriers.values()):
        return 0
    fs = sorted(carriers, key=str)
    opts = [list(matchings(sorted(carriers[f]))) for f in fs]
    total = 1
    for o in opts:
        total *= len(o)
    if limit and total > limit:
        return None
    good = 0
    for choice in itertools.product(*opts):
        asg = dict(zip(fs, choice))
        if check_assignment(inst, asg)[0]:
            good += 1
    return good
