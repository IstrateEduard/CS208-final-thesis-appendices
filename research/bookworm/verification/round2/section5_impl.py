"""Round-2 referee: independent implementation of Section 5 of the note
(research/bookworm/bookworm_in_p.md, v0.2), written from the TEXT of the note only,
before reading bookworm/fast.py.

Encoding (that of the round-1 referee, ref_impl.py):
  cell: int d >= 0 = written digit d; -j (j >= 1) = blank of level j
  column: (a, b, s);  allcols: all columns least significant first INCLUDING the
  boundary column (0, 0, top).

No digit is ever enumerated in this file except in the functions whose names end in
`_enum` (definitions, used only for testing).

Infinite end points are represented by None (lo None = -infinity, hi None = +infinity);
no floats anywhere.
"""
from itertools import product



def cap(x):
    return x if x < 2 else 2


# ---------------------------------------------------------------------------------
# 5.1  chi and (2)
# ---------------------------------------------------------------------------------
def chi(n, e):
    """the unique pair (c, c') with e = n c' - c, or None."""
    if e == 0:
        return (0, 0)
    if e == -1:
        return (1, 0)
    if e == n:
        return (0, 1)
    if e == n - 1:
        return (1, 1)
    return None


def shape(col, j):
    """(p, q) = number of addend cells / sum cells of the column that are blanks of level j."""
    p = sum(1 for x in col[:-1] if x == -j)
    q = 1 if col[-1] == -j else 0
    return p, q


def rLU(n, p, q):
    return p + q, -(n - 1) * q, (n - 1) * p


def written_sum(col):
    """x_i: signed sum of the written digits of the column."""
    return sum(x for x in col[:-1] if x >= 0) - (col[-1] if col[-1] >= 0 else 0)


# ---------------------------------------------------------------------------------
# 5.3  Lemma 5 (formula as printed)
# ---------------------------------------------------------------------------------
def lemma5(r, L, U, lo, hi, x):
    """cap(h(x)), h(x) = #{w : lo <= x + d(w) <= hi}; lo/hi may be None (infinite)."""
    left = None if lo is None else lo - U      # lo - U
    right = None if hi is None else hi - L     # hi - L
    if (left is not None and x < left) or (right is not None and x > right):
        return 0
    if (left is not None and x == left) or (right is not None and x == right):
        return 1
    # lo - U < x < hi - L
    lo_lt_hi = (lo is None) or (hi is None) or (lo < hi)
    if r >= 2 or (r == 1 and lo_lt_hi):
        return 2
    return 1


# ---------------------------------------------------------------------------------
# 5.4  pieces of beta_j  (Lemma 6)
# ---------------------------------------------------------------------------------
def chi_pieces(n):
    """pieces of beta_0 = chi: list of (lo, hi, value), increasing, covering Z."""
    ps = [(None, -2, None), (-1, -1, (1, 0)), (0, 0, (0, 0))]
    if n >= 3:
        ps.append((1, n - 2, None))
    ps += [(n - 1, n - 1, (1, 1)), (n, n, (0, 1)), (n + 1, None, None)]
    return ps


def next_pieces(n, pieces, p, q, level, merge=True):
    """pieces of beta_level from the pieces of beta_{level-1}; (p, q) = shape of the
    level-`level` blanks of the column.  Values are sparse functions: frozenset of
    (b, count) with count in {1, 2}."""
    r, L, U = rLU(n, p, q)
    if r == 0:
        out = []
        for lo, hi, b in pieces:
            if level == 1 and b is None:
                out.append((lo, hi, frozenset()))
            else:
                out.append((lo, hi, frozenset({(b, 1)})))
        return merge_pieces(out) if merge else out
    bps = set()
    for lo, hi, b in pieces:
        if level == 1 and b is None:
            continue
        if lo is not None:
            bps.add(lo - U)
            bps.add(lo - U + 1)
        if hi is not None:
            bps.add(hi - L)
            bps.add(hi - L + 1)
    bps = sorted(bps)
    if not bps:
        ivs = [(None, None)]
    else:
        ivs = [(None, bps[0] - 1)]
        for a, b2 in zip(bps, bps[1:]):
            ivs.append((a, b2 - 1))
        ivs.append((bps[-1], None))
    out = []
    for a, b2 in ivs:
        x = a if a is not None else (b2 if b2 is not None else 0)
        acc = {}
        for lo, hi, b in pieces:
            if level == 1 and b is None:
                continue
            c = lemma5(r, L, U, lo, hi, x)
            if c:
                acc[b] = acc.get(b, 0) + c
        out.append((a, b2, frozenset((b, cap(c)) for b, c in acc.items())))
    return merge_pieces(out) if merge else out


def merge_pieces(pieces):
    out = []
    for lo, hi, v in pieces:
        if out and out[-1][2] == v:
            out[-1] = (out[-1][0], hi, v)
        else:
            out.append((lo, hi, v))
    return out


_PIECE_CACHE = {}


def column_pieces(n, col, j, merge=True):
    """pieces of beta_j for the column (j >= 0).  Depends only on n and on which cells are
    blanks of which level <= j (cached on that; the cache is a speed-up only)."""
    key = (n, tuple(c if (c < 0 and -c <= j) else 0 for c in col), j, merge)
    ps = _PIECE_CACHE.get(key)
    if ps is not None:
        return ps
    ps = chi_pieces(n)
    for lev in range(1, j + 1):
        p, q = shape(col, lev)
        ps = next_pieces(n, ps, p, q, lev, merge)
    if len(_PIECE_CACHE) > 20000:
        _PIECE_CACHE.clear()
    _PIECE_CACHE[key] = ps
    return ps


def piece_value(pieces, x):
    for lo, hi, v in pieces:
        if (lo is None or lo <= x) and (hi is None or x <= hi):
            return v
    raise AssertionError("pieces do not cover %r" % (x,))


def values_meeting(pieces, A, B):
    """(value, a number in the piece and in [A, B]) for the pieces that meet [A, B]."""
    out = []
    for lo, hi, v in pieces:
        a = A if lo is None else max(lo, A)
        b = B if hi is None else min(hi, B)
        if a <= b:
            out.append((v, a))
    return out


# ---------------------------------------------------------------------------------
# 5.2  T_j, and the state machinery of Section 4 (init, Acc)
# ---------------------------------------------------------------------------------
class Machine:
    def __init__(self):
        self.memo = {}
        self.accmemo = {}

    def T(self, j, beta, g):
        key = (j, beta, g)
        r = self.memo.get(key)
        if r is not None:
            return r
        if j == 1:
            new = [0, 0]
            for (c, c2), cnt in beta:
                new[c2] += cnt * g[c]
            r = (cap(new[0]), cap(new[1]))
        else:
            acc = {}
            for b, cnt in beta:
                for q, v in g:
                    q2 = self.T(j - 1, b, q)
                    acc[q2] = acc.get(q2, 0) + cnt * v
            r = frozenset((q2, cap(v)) for q2, v in acc.items() if v > 0)
        self.memo[key] = r
        return r

    def init(self, j):
        if j == 1:
            return (1, 0)
        return frozenset({(self.init(j - 1), 1)})

    def acc(self, j, g):
        key = (j, g)
        r = self.accmemo.get(key)
        if r is None:
            if j == 1:
                r = (g[0] == 1)
            else:
                r = cap(sum(v for q, v in g if self.acc(j - 1, q))) == 1
            self.accmemo[key] = r
        return r


# ---------------------------------------------------------------------------------
# 5.5  the algorithm
# ---------------------------------------------------------------------------------
def digits_with_sum(n, col, level, d):
    """digits for the level-`level` blanks of col with signed sum d (L <= d <= U).
    Returns dict row -> digit."""
    rows_add = [r for r in range(len(col) - 1) if col[r] == -level]
    has_sum = col[-1] == -level
    out = {}
    if d < 0:
        assert has_sum and -d <= n - 1
        out[len(col) - 1] = -d
        for r in rows_add:
            out[r] = 0
        return out
    if has_sum:
        out[len(col) - 1] = 0
    rest = d
    for r in rows_add:
        y = min(rest, n - 1)
        out[r] = y
        rest -= y
    assert rest == 0
    return out


def solve5(n, allcols, k, witness=False, stats=None, merge=True):
    """Level-k problem by Section 5.  Returns bool, or (bool, filling) with filling a
    dict (column index, row) -> digit for the level-k blanks (None if answer is no)."""
    M = Machine()
    if k == 1:
        st = (1, 0)
        wit = {0: {}, 1: None}
        for i, col in enumerate(allcols):
            x = written_sum(col)
            ps = column_pieces(n, col, 1, merge)
            beta = piece_value(ps, x)
            if stats is not None:
                stats['pieces'] = max(stats.get('pieces', 0), len(ps))
            if witness:
                p, q = shape(col, 1)
                r, L, U = rLU(n, p, q)
                nw = {0: None, 1: None}
                for (c, c2), cnt in beta:
                    if wit[c] is not None and nw[c2] is None:
                        d = n * c2 - c - x
                        assert L <= d <= U
                        f = dict(wit[c])
                        for row, y in digits_with_sum(n, col, 1, d).items():
                            f[(i, row)] = y
                        nw[c2] = f
                wit = nw
            st = M.T(1, beta, st)
        ans = st[0] != 0
        if witness:
            return ans, (wit[0] if ans else None)
        return ans
    R = {M.init(k - 1): None}
    for i, col in enumerate(allcols):
        x = written_sum(col)
        ps = column_pieces(n, col, k - 1, merge)
        if stats is not None:
            stats['pieces'] = max(stats.get('pieces', 0), len(ps))
        p, q = shape(col, k)
        r, L, U = rLU(n, p, q)
        vals = values_meeting(ps, x + L, x + U)
        R2 = {}
        for g, back in R.items():
            for b, num in vals:
                g2 = M.T(k - 1, b, g)
                if g2 not in R2:
                    R2[g2] = (back, i, num - x)
        R = R2
        if stats is not None:
            stats['R'] = max(stats.get('R', 0), len(R))
    for g, back in R.items():
        if M.acc(k - 1, g):
            if not witness:
                return True
            f = {}
            while back is not None:
                back, i, d = back
                for row, y in digits_with_sum(n, allcols[i], k, d).items():
                    f[(i, row)] = y
            return True, f
    return (False, None) if witness else False


def statement5(n, allcols, j):
    """S_j: EXISTS! v_j ... EXISTS! v_1 : valid, for an instance with no blank of level > j.
    Digit-free: run_j(i) = T_j(beta_j(x_i))(run_j(i-1)), accept iff in Acc_j.
    j = 0: plain validity."""
    if j == 0:
        c = 0
        for col in allcols:
            pr = chi(n, written_sum(col))
            if pr is None or pr[0] != c:
                return False
            c = pr[1]
        return c == 0
    M = Machine()
    g = M.init(j)
    for col in allcols:
        ps = column_pieces(n, col, j)
        g = M.T(j, piece_value(ps, written_sum(col)), g)
    return M.acc(j, g)


def apply_filling(allcols, f):
    cols = [list(c) for c in allcols]
    for (i, row), y in f.items():
        cols[i][row] = y
    return [tuple(c) for c in cols]


# ---------------------------------------------------------------------------------
# definitions by enumeration (testing only)
# ---------------------------------------------------------------------------------
def dvalues_enum(n, p, q):
    """list of d(w) over all fillings w of p addend cells and q sum cells."""
    out = []
    for w in product(range(n), repeat=p + q):
        out.append(sum(w[:p]) - sum(w[p:]))
    return out


def beta_enum(n, col, j, x, _cache=None):
    """beta_j(x) literally by 5.2 (enumerating digits)."""
    if j == 0:
        return chi(n, x)
    if _cache is None:
        _cache = {}
    key = (j, x)
    if key in _cache:
        return _cache[key]
    p, q = shape(col, j)
    acc = {}
    for d in dvalues_enum(n, p, q):
        b = beta_enum(n, col, j - 1, x + d, _cache)
        if j == 1 and b is None:
            continue
        acc[b] = acc.get(b, 0) + 1
    r = frozenset((b, cap(c)) for b, c in acc.items())
    _cache[key] = r
    return r


def brute(n, allcols, k):
    """the definition: EX v_k EX! v_{k-1} ... EX! v_1 : valid.  Own code: enumerate all
    valid fillings by a carry search, then evaluate the quantifiers by counting."""
    order = []
    for lev in range(k, 0, -1):
        for i, col in enumerate(allcols):
            for row, c in enumerate(col):
                if c == -lev:
                    order.append((i, row))
    idx = {pos: t for t, pos in enumerate(order)}
    nlev = [sum(1 for col in allcols for c in col if c == -lev) for lev in range(k, 0, -1)]
    sols = []
    cur = [0] * len(order)

    def rec(i, carry):
        if i == len(allcols):
            if carry == 0:
                sols.append(tuple(cur))
            return
        col = allcols[i]
        blanks = [row for row in range(3) if col[row] < 0]
        for w in product(range(n), repeat=len(blanks)):
            d = list(col)
            for row, y in zip(blanks, w):
                d[row] = y
            tot = d[0] + d[1] + carry
            if tot % n != d[2]:
                continue
            for row, y in zip(blanks, w):
                cur[idx[(i, row)]] = y
            rec(i + 1, tot // n)

    rec(0, 0)

    def holds(sset, depth):
        """sset: solutions sharing the prefix for levels k..(k-depth+1); statement for the
        remaining levels: depth == number of levels already fixed."""
        # number of fillings of the next level for which the inner statement holds
        if depth == k:
            return len(sset) >= 1   # nothing left: valid iff a solution with this prefix exists
        start = sum(nlev[:depth])
        end = start + nlev[depth]
        groups = {}
        for s in sset:
            groups.setdefault(s[start:end], []).append(s)
        cnt = 0
        for gkey, gs in groups.items():
            if depth + 1 == k:
                ok = True            # a full valid filling
            else:
                ok = holds_unique(gs, depth + 1)
            if ok:
                cnt += 1
        return cnt

    def holds_unique(sset, depth):
        return holds(sset, depth) == 1

    if not sols:
        return False
    # top level: EXISTS v_k such that S_{k-1}
    if k == 1:
        return True
    start, end = 0, nlev[0]
    groups = {}
    for s in sols:
        groups.setdefault(s[start:end], []).append(s)
    for gkey, gs in groups.items():
        if holds_unique(gs, 1):
            return True
    return False
