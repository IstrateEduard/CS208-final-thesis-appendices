"""Independent referee implementation for the level-k additive restoration problem.

Written from the paper (FUN 2026, article 12: Definitions 4-5, Section 4.1, Section 6)
and from Section 4 of the note research/bookworm/bookworm_in_p.md, WITHOUT reading
bookworm/restoration.py or research/candidates/.

Encoding (my own, deliberately different from the project's)
------------------------------------------------------------
A cell is an int: d >= 0 is the written digit d;  -j (j >= 1) is a blank of level j.
A column is a tuple (x_1, ..., x_r, s): r addend cells followed by the sum cell.
`allcols` is the list of ALL columns, least significant first, INCLUDING the boundary
column(s) (0, ..., 0, top).  For the paper's problem r = 2 and there is exactly one
boundary column C_{m+1} = (0, 0, alpha).

Contents
--------
bf_literal     (a1) literal evaluation of  EX v_k  EX! v_{k-1} ... EX! v_1 : valid,
                    by enumerating every assignment, validity by INTEGER arithmetic.
bf_grouping    (a2) evaluation from the solution set (solutions found by a
                    carry-propagating search), quantifiers evaluated by projection/counting.
Tower          (b)  the algorithm of Section 4 of the note (capped counting machines),
                    states built lazily.
printed_level2 (c)  the level-2 algorithm as printed in Section 6.2 of the paper.
printed_level1      the reachability test printed in Section 6.1 of the paper.
"""
from itertools import product
from collections import Counter


# ----------------------------------------------------------------------------------
# helpers
# ----------------------------------------------------------------------------------
def mk(n, cols, top=0):
    """Two-addend instance in the paper's format: cols = [(a, b, s), ...] least
    significant first, top = cell of the boundary column C_{m+1} = (0, 0, top)."""
    return n, [tuple(c) for c in cols] + [(0, 0, top)]


def dom_of(n, domains, i, r):
    """Allowed digits of the blank at column i, row r."""
    if domains is not None and (i, r) in domains:
        return domains[(i, r)]
    return range(n)


def blank_positions(allcols, level):
    return [(i, r) for i, col in enumerate(allcols) for r, x in enumerate(col) if x == -level]


def max_level(allcols):
    return max([-x for col in allcols for x in col if x < 0], default=0)


def valid_integer(n, cells):
    """Validity of a completely filled table by integer arithmetic:
    (sum of the addends as numbers) == (the sum row as a number)."""
    tot = 0
    w = 1
    for col in cells:
        tot += (sum(col[:-1]) - col[-1]) * w
        w *= n
    return tot == 0


def valid_carry(n, cells):
    """Validity by the paper's carry rule (Section 4.1): carries propagate from the
    least significant column, each column's sum digit must match, final carry 0."""
    c = 0
    for col in cells:
        tot = sum(col[:-1]) + c
        if tot % n != col[-1]:
            return False
        c = tot // n          # for r = 2: 0 if c1 + c2 + carry < n, else 1
    return c == 0


# ----------------------------------------------------------------------------------
# (a1) literal brute force
# ----------------------------------------------------------------------------------
def bf_literal(n, allcols, k, t=1, domains=None, validity=valid_integer, return_count=False):
    """EX v_k : EX! v_{k-1} : ... : EX! v_1 : valid     (Definition 5 of the paper).
    Every quantifier is evaluated by enumerating all assignments and counting exactly
    (no early exit).  `t` generalises EX! to 'exactly t'."""
    assert max_level(allcols) <= k
    cells = [list(col) for col in allcols]
    pos = {j: blank_positions(allcols, j) for j in range(1, k + 1)}
    doms = {j: [dom_of(n, domains, i, r) for (i, r) in pos[j]] for j in range(1, k + 1)}

    def count(j):
        """number of assignments to the level-j blanks for which the inner statement
        (levels j-1 .. 1) holds, the levels above j being already written in `cells`"""
        c = 0
        for vals in product(*doms[j]):
            for (i, r), v in zip(pos[j], vals):
                cells[i][r] = v
            if j == 1:
                ok = validity(n, cells)
            else:
                ok = (count(j - 1) == t)
            if ok:
                c += 1
        return c

    top = count(k)
    if return_count:
        return top
    return top >= 1


def count_solutions_bruteforce(n, allcols, domains=None, validity=valid_integer):
    """Number of valid fillings when every blank is treated as level 1."""
    flat = [tuple(-1 if x < 0 else x for x in col) for col in allcols]
    return bf_literal(n, flat, 1, domains=_remap(domains), validity=validity, return_count=True)


def _remap(domains):
    return domains


# ----------------------------------------------------------------------------------
# (a2) solution set + grouping
# ----------------------------------------------------------------------------------
def solution_set(n, allcols, k, domains=None, limit=None):
    """All valid fillings, each as a tuple of digits ordered by level DESCENDING
    (level k blanks first, ..., level 1 blanks last).  Carry-propagating search."""
    order = []
    for j in range(k, 0, -1):
        order.extend(blank_positions(allcols, j))
    index = {p: a for a, p in enumerate(order)}
    out = []
    cur = [None] * len(order)
    m = len(allcols)
    ncarry = len(allcols[0]) - 1

    # Performance only (added after the first test campaign, see the report): alive[i] is
    # the set of carries into column i from which the remaining columns can be completed.
    # It prunes dead prefixes; the set of solutions returned is unchanged.
    alive = [set() for _ in range(m + 1)]
    alive[m] = {0}
    for i in range(m - 1, -1, -1):
        col = allcols[i]
        bl = [r for r, x in enumerate(col) if x < 0]
        fixed = list(col)
        for vals in product(*[dom_of(n, domains, i, r) for r in bl]):
            for r, v in zip(bl, vals):
                fixed[r] = v
            base = sum(fixed[:-1])
            for c in range(ncarry):
                tot = base + c
                if tot % n == fixed[-1] and (tot // n) in alive[i + 1]:
                    alive[i].add(c)

    def rec(i, c):
        if limit is not None and len(out) > limit:
            return
        if i == m:
            if c == 0:
                out.append(tuple(cur))
            return
        col = allcols[i]
        bl = [r for r, x in enumerate(col) if x < 0]
        fixed = list(col)
        for vals in product(*[dom_of(n, domains, i, r) for r in bl]):
            for r, v in zip(bl, vals):
                fixed[r] = v
            tot = sum(fixed[:-1]) + c
            if tot % n != fixed[-1] or (tot // n) not in alive[i + 1]:
                continue
            for r, v in zip(bl, vals):
                cur[index[(i, r)]] = v
            rec(i + 1, tot // n)

    rec(0, 0)
    return order, out


def bf_grouping(n, allcols, k, t=1, domains=None, limit=None):
    """Level-k statement evaluated from the solution set A:
       G_1 = { a on levels >= 2 : exactly t solutions extend a }
       G_j = { a on levels >  j : exactly t  v_j  with (a, v_j) in G_{j-1} }
       answer = (G_{k-1} nonempty)   [k = 1: A nonempty]."""
    assert max_level(allcols) <= k
    order, A = solution_set(n, allcols, k, domains=domains, limit=limit)
    if limit is not None and len(A) > limit:
        return None
    if k == 1:
        return len(A) > 0
    nb = {j: len(blank_positions(allcols, j)) for j in range(1, k + 1)}
    L = {}
    acc = 0
    for j in range(k, 0, -1):          # L[j] = number of blanks of level > j
        L[j] = acc
        acc += nb[j]
    cnt = Counter(sol[:L[1]] for sol in A)
    G = [a for a, c in cnt.items() if c == t]
    for j in range(2, k):
        cnt = Counter(a[:L[j]] for a in G)
        G = [a for a, c in cnt.items() if c == t]
    return len(G) > 0


def count_solutions_dp(n, allcols, domains=None):
    """Exact number of valid fillings (all blanks alike), by a carry DP with exact
    (uncapped) counts.  Used only to bound the size of the instances given to the
    brute forces, and as a reference for the uniqueness test (Theorem B)."""
    r = len(allcols[0]) - 1
    ways = {0: 1}
    for i, col in enumerate(allcols):
        bl = [q for q, x in enumerate(col) if x < 0]
        fixed = list(col)
        new = {}
        for vals in product(*[dom_of(n, domains, i, q) for q in bl]):
            for q, v in zip(bl, vals):
                fixed[q] = v
            base = sum(fixed[:-1])
            for c, w in ways.items():
                tot = base + c
                if tot % n == fixed[-1]:
                    new[tot // n] = new.get(tot // n, 0) + w
        ways = new
    return ways.get(0, 0)


# ----------------------------------------------------------------------------------
# (b) the algorithm of Section 4 of the note
# ----------------------------------------------------------------------------------
class Tower:
    """Capped-counting machines of Section 4.2 of the note.

    Q_1 state: tuple (q_0, ..., q_{r-1}) of capped counts, one per carry value.
    Q_j state (j >= 2): a function Q_{j-1} -> {0..cap}, stored sparsely as a
    frozenset of (q, value) pairs with value > 0 (missing = 0).
    """

    def __init__(self, n, allcols, k, t=1, domains=None):
        assert max_level(allcols) <= k
        self.n = n
        self.cols = [tuple(c) for c in allcols]
        self.k = k
        self.t = t
        self.capv = t + 1
        self.r = len(self.cols[0]) - 1          # number of addends = number of carry values
        self.domains = domains
        self.last = len(self.cols) - 1
        self.memo = {}
        self.accmemo = {}
        self.max_R = 0
        self.steps = 0
        # u0[i]: the column with written digits kept and blanks as None
        self.u0 = [tuple(x if x >= 0 else None for x in col) for col in self.cols]
        self._lf = {}

    # -- local fillings --------------------------------------------------------
    def local_fillings(self, i, j):
        """All u-extensions: list of dicts row -> digit for the level-j blanks of column i."""
        key = (i, j)
        if key not in self._lf:
            rows = [r for r, x in enumerate(self.cols[i]) if x == -j]
            doms = [dom_of(self.n, self.domains, i, r) for r in rows]
            self._lf[key] = (rows, [tuple(v) for v in product(*doms)])
        return self._lf[key]

    @staticmethod
    def put(u, rows, vals):
        if not rows:
            return u
        u = list(u)
        for r, v in zip(rows, vals):
            u[r] = v
        return tuple(u)

    def cap(self, x):
        return x if x < self.capv else self.capv

    # -- initial and accepting elements -----------------------------------------
    def init(self, j):
        if j == 1:
            return (1,) + (0,) * (self.r - 1)
        return frozenset({(self.init(j - 1), 1)})

    def acc(self, j, state):
        key = (j, state)
        if key in self.accmemo:
            return self.accmemo[key]
        if j == 1:
            res = (state[0] == self.t)
        else:
            s = 0
            for q, v in state:
                if self.acc(j - 1, q):
                    s += v
            res = (self.cap(s) == self.t)
        self.accmemo[key] = res
        return res

    # -- step functions -----------------------------------------------------------
    def allows(self, i, digits, c, c2):
        """column i, completely filled, allows carries (c, c2)."""
        ok = (sum(digits[:-1]) + c == digits[-1] + self.n * c2)
        if i == self.last:
            ok = ok and c2 == 0
        return ok

    def step(self, j, state, i, u):
        """step_j(state, i, u): u gives digits to every cell of column i of level > j
        (and the written digits); cells of level <= j are None in u."""
        key = (j, i, u, state)
        if key in self.memo:
            return self.memo[key]
        self.steps += 1
        rows, fills = self.local_fillings(i, j)
        if j == 1:
            new = [0] * self.r
            for w in fills:
                d = self.put(u, rows, w)
                for c in range(self.r):
                    if state[c] == 0:
                        continue
                    for c2 in range(self.r):
                        if self.allows(i, d, c, c2):
                            new[c2] += state[c]
            res = tuple(self.cap(x) for x in new)
        else:
            new = {}
            for w in fills:
                uw = self.put(u, rows, w)
                for q, v in state:
                    q2 = self.step(j - 1, q, i, uw)
                    new[q2] = new.get(q2, 0) + v
            res = frozenset((q2, self.cap(v)) for q2, v in new.items() if v > 0)
        self.memo[key] = res
        return res

    # -- runs (for checking the lemmas) ---------------------------------------------
    def run(self, j, U, upto):
        """run_j(U, upto).  U: dict (column, row) -> digit for the blanks of level > j
        (only columns < upto are looked at).  `upto` counts columns: 0 .. len(cols)."""
        state = self.init(j)
        for i in range(upto):
            u = list(self.u0[i])
            for r, x in enumerate(self.cols[i]):
                if x < -j:
                    u[r] = U[(i, r)]
            state = self.step(j, state, i, tuple(u))
        return state

    # -- the algorithm of Section 4.4 ----------------------------------------------
    def decide(self, witness=False):
        k = self.k
        if k == 1:
            fin = self.run(1, {}, len(self.cols))
            return fin[0] != 0
        R = {self.init(k - 1): ()}
        for i in range(len(self.cols)):
            rows, fills = self.local_fillings(i, k)
            newR = {}
            for g, hist in R.items():
                for w in fills:
                    u = self.put(self.u0[i], rows, w)
                    g2 = self.step(k - 1, g, i, u)
                    if g2 not in newR:
                        newR[g2] = hist + (tuple(zip([(i, r) for r in rows], w)),) if witness else ()
            R = newR
            self.max_R = max(self.max_R, len(R))
        for g, hist in R.items():
            if self.acc(k - 1, g):
                if witness:
                    V = {}
                    for part in hist:
                        for p, v in part:
                            V[p] = v
                    return True, V
                return True
        return (False, None) if witness else False

    def unique_solution(self):
        """Theorem B: exactly one valid filling, all blanks treated alike."""
        flat = [tuple(-1 if x < 0 else x for x in col) for col in self.cols]
        T = Tower(self.n, flat, 1, t=self.t, domains=self.domains)
        fin = T.run(1, {}, len(flat))
        return fin[0] == self.t


def tower_decide(n, allcols, k, t=1, domains=None):
    return Tower(n, allcols, k, t=t, domains=domains).decide()


# ----------------------------------------------------------------------------------
# (c) the algorithms as PRINTED in Section 6 of the paper
# ----------------------------------------------------------------------------------
def printed_edge2(n, col, b, b2):
    """Section 6.2: edge v_{i-1,b} -> v_{i,b2} iff there exists an assignment to the
    type-2 entries of the column such that there exists a UNIQUE way to fill in the
    type-1 entries of the column, consistent with carry-in b and carry-out b2."""
    t2 = [r for r, x in enumerate(col) if x == -2]
    t1 = [r for r, x in enumerate(col) if x == -1]
    d = list(col)
    for z in product(range(n), repeat=len(t2)):
        for r, v in zip(t2, z):
            d[r] = v
        cnt = 0
        for y in product(range(n), repeat=len(t1)):
            for r, v in zip(t1, y):
                d[r] = v
            if sum(d[:-1]) + b == d[-1] + n * b2:
                cnt += 1
        if cnt == 1:
            return True
    return False


def printed_level2(n, allcols, start=(0,), end=(0,), edge=printed_edge2):
    """Section 6.2 as printed: vertices v_{i,b}; edges by `edge`; answer yes iff there
    is a path from v_{0,0} to v_{m+1,0}.  (`start`/`end` allow the looser reading of
    Section 6.1 'from v_{0,0} and v_{0,1} to v_{m+1,0} or v_{m+1,1}'.)"""
    assert all(x >= -2 for col in allcols for x in col)
    reach = set(start)
    for col in allcols:
        new = set()
        for b in reach:
            for b2 in (0, 1):
                if edge(n, col, b, b2):
                    new.add(b2)
        reach = new
        if not reach:
            return False
    return any(b in reach for b in end)


def printed_edge1(n, col, b, b2):
    """Definition 14 / Lemma 16: the column is feasible with carries (b, b2): some
    assignment to its variables is consistent with carry-in b and carry-out b2."""
    bl = [r for r, x in enumerate(col) if x < 0]
    d = list(col)
    for y in product(range(n), repeat=len(bl)):
        for r, v in zip(bl, y):
            d[r] = v
        if sum(d[:-1]) + b == d[-1] + n * b2:
            return True
    return False


def printed_level1(n, allcols, start=(0,), end=(0,)):
    """Section 6.1 as printed: reachability in the graph of feasible carry transitions."""
    reach = set(start)
    for col in allcols:
        new = set()
        for b in reach:
            for b2 in (0, 1):
                if printed_edge1(n, col, b, b2):
                    new.add(b2)
        reach = new
    return any(b in reach for b in end)


# ----------------------------------------------------------------------------------
# pretty printing
# ----------------------------------------------------------------------------------
def show(n, allcols):
    """Human-readable form, most significant column first."""
    def cell(x):
        if x >= 0:
            return str(x) if x < 10 else "(%d)" % x
        return "_" if x == -1 else "_%d" % (-x)
    r = len(allcols[0]) - 1
    rows = []
    for q in range(r + 1):
        rows.append(" ".join(cell(col[q]) for col in reversed(allcols)))
    return "base %d | " % n + "  +  ".join(rows[:-1]) + "  =  " + rows[-1] + \
           "   (leftmost column is the boundary column C_{m+1})"
