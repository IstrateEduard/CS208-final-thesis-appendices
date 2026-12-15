"""Round-2 referee tests (e), (f) and code-vs-text probes: my Section 5 implementation
(section5_impl.py) against bookworm/fast.py (read only AFTER tests a-d had been run).

usage: python3 section5_test_ef.py pieces | exact | e [seed] | f1 [seed] | f2 [seed] | ops | scale | bigbase
"""
import sys, os, random, time
from itertools import product
from math import comb
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", "..", ".."))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.dirname(HERE))
sys.path.insert(0, ROOT)
import section5_impl as S
import ref_impl as RI
from bookworm import fast as F
from bookworm import restoration as R
from section5_test_abcd import rand_instance, nblanks


def to_proj(n, allcols):
    cell = lambda c: ("d", c) if c >= 0 else ("b", -c)
    cols = [tuple(cell(c) for c in col) for col in allcols[:-1]]
    return R.make(n, cols, cell(allcols[-1][2]))


def proj_col(col):
    return tuple(("d", c) if c >= 0 else ("b", -c) for c in col)


def norm_pieces(ps):
    return [(None if lo == -F.INF else lo, None if hi == F.INF else hi, v) for lo, hi, v in ps]


def fast_pieces(n, col, j):
    """pieces of beta_j of the column according to bookworm/fast.py (base_pieces + lift)."""
    pcol = proj_col(col)
    ps = F.base_pieces(n)
    for level in range(1, j + 1):
        rows, L, U = F._level_shape(pcol, n, level)
        ps = F.lift(ps, L, U, len(rows), level)
    return norm_pieces(ps)


BASES_BIG = [10**6, 10**12, 10**18, 2**60 - 93, 2**64 + 13, 10**30 + 57, 10**100, 2**521 - 1]


def test_pieces():
    """the pieces of beta_j, mine vs fast.py, exact equality of the lists, all patterns
    with levels 0..4, j = 0..4, many bases."""
    total = bad = 0
    mx = {}
    bases = list(range(2, 41)) + [63, 64, 65, 100, 257, 1000] + BASES_BIG
    for n in bases:
        for pat in product(range(0, 5), repeat=3):
            col = tuple(-l if l else 0 for l in pat)
            for j in range(0, 5):
                mine = S.column_pieces(n, col, j)
                theirs = fast_pieces(n, col, j)
                total += 1
                mx[n] = max(mx.get(n, 0), len(theirs))
                if mine != theirs:
                    bad += 1
                    if bad <= 5:
                        print("PIECES DIFFER", n, col, j)
    print("pieces mine vs bookworm.fast: %d (base, pattern, level) cases, %d differ" % (total, bad))
    print("largest number of pieces produced by bookworm.fast.lift per base:",
          {(n if n < 10**5 else "~2^%d" % n.bit_length()): v for n, v in mx.items()})


# ---- exact counting (independent of Lemma 5): inclusion-exclusion -------------------
def n_le(n, r, T):
    """#{(y_1..y_r) in [0, n-1]^r : sum <= T}"""
    if T < 0:
        return 0
    tot = 0
    for i in range(r + 1):
        a = T - i * n + r
        if a >= r:
            tot += (-1) ** i * comb(r, i) * comb(a, r)
    return tot


def exact_hits(n, p, q, lo, hi, x):
    """exact #{w : lo <= x + d(w) <= hi} by closed form (d = sum of r digits - (n-1) q)."""
    r, L, U = S.rLU(n, p, q)
    A = L if lo is None else max(L, lo - x)
    B = U if hi is None else min(U, hi - x)
    if A > B:
        return 0
    off = (n - 1) * q
    return n_le(n, r, B + off) - n_le(n, r, A - 1 + off)


def test_exact(seed=3):
    """(1) the closed form itself against enumeration for small bases;
    (2) Lemma 5 against the closed form for huge bases, x and lo, hi at and around all critical values;
    (3) beta_j pieces against 'exact count over the pieces of beta_{j-1}' at all break points +-2
        and random points, huge bases, all patterns."""
    rng = random.Random(seed)
    # (1)
    c1 = 0
    for n in range(2, 7):
        for p in range(3):
            for q in range(2):
                dv = S.dvalues_enum(n, p, q)
                for lo in [None] + list(range(-2 * n - 2, 3 * n + 2)):
                    for hi in list(range(-2 * n - 2, 3 * n + 2)) + [None]:
                        if lo is not None and hi is not None and lo > hi:
                            continue
                        for x in range(-2 * n - 2, 2 * n + 3, 1):
                            h = sum(1 for d in dv if (lo is None or lo <= x + d) and (hi is None or x + d <= hi))
                            assert h == exact_hits(n, p, q, lo, hi, x), (n, p, q, lo, hi, x)
                            c1 += 1
    print("exact closed form vs enumeration: %d cases equal" % c1, flush=True)
    # (2)
    c2 = bad2 = 0
    for n in [8, 9, 50, 1000] + BASES_BIG:
        for p in range(3):
            for q in range(2):
                r, L, U = S.rLU(n, p, q)
                crit = sorted({c * (n - 1) + o for c in range(-4, 5) for o in range(-3, 4)}
                              | {c * n + o for c in range(-3, 4) for o in range(-2, 3)}
                              | {rng.randrange(-4 * n, 4 * n) for _ in range(6)})
                los = [None] + crit
                his = crit + [None]
                for lo in los:
                    for hi in his:
                        if lo is not None and hi is not None and lo > hi:
                            continue
                        # x at the two end values, next to them, and inside
                        xs = set()
                        if lo is not None:
                            xs |= {lo - U + o for o in (-2, -1, 0, 1, 2)}
                        if hi is not None:
                            xs |= {hi - L + o for o in (-2, -1, 0, 1, 2)}
                        xs |= {rng.choice(crit) for _ in range(3)}
                        for x in xs:
                            c2 += 1
                            if S.lemma5(r, L, U, lo, hi, x) != S.cap(exact_hits(n, p, q, lo, hi, x)) or \
                               F.capped_hits(-F.INF if lo is None else lo, F.INF if hi is None else hi, L, U, r, x) \
                               != S.cap(exact_hits(n, p, q, lo, hi, x)):
                                bad2 += 1
                                if bad2 <= 5:
                                    print("LEMMA5 vs EXACT MISMATCH", n, p, q, lo, hi, x)
    print("Lemma 5 (mine and fast.capped_hits) vs exact closed form, bases up to 2^521: %d cases, %d mismatches" % (c2, bad2), flush=True)
    # (3)
    c3 = bad3 = 0
    for n in [8, 50] + BASES_BIG:
        for pat in product(range(0, 4), repeat=3):
            col = tuple(-l if l else 0 for l in pat)
            prev = S.chi_pieces(n)
            for j in range(1, 4):
                p, q = S.shape(col, j)
                cur = S.column_pieces(n, col, j)
                pts = set()
                for lo, hi, v in cur:
                    for e in (lo, hi):
                        if e is not None:
                            pts |= {e - 2, e - 1, e, e + 1, e + 2}
                pts |= {rng.randrange(-3 * n, 3 * n) for _ in range(10)}
                for x in pts:
                    acc = {}
                    for lo, hi, b in prev:
                        if j == 1 and b is None:
                            continue
                        h = exact_hits(n, p, q, lo, hi, x)
                        if h:
                            acc[b] = acc.get(b, 0) + h
                    want = frozenset((b, S.cap(h)) for b, h in acc.items())
                    c3 += 1
                    if S.piece_value(cur, x) != want:
                        bad3 += 1
                        if bad3 <= 5:
                            print("BETA vs EXACT MISMATCH", n, col, j, x)
                prev = cur
    print("beta_j pieces vs exact counting over the pieces of beta_{j-1}, huge bases: %d points, %d mismatches" % (c3, bad3))


# ---- (e) --------------------------------------------------------------------------
def special_digits(n):
    return sorted({d for d in (0, 1, 2, 3, n - 1, n - 2, n - 3, n - 4, n // 2, n // 2 - 1, n // 2 + 1, (n - 1) // 2)
                   if 0 <= d < n})


def cross_one(n, allcols, k, C):
    """mine vs bookworm.fast on one instance; fillings checked crosswise."""
    inst = to_proj(n, allcols)
    a1, f1 = S.solve5(n, allcols, k, witness=True)
    a2, f2 = F.solve_fast(inst, k)
    C['n'] += 1
    if a1 != a2:
        C['bad'] += 1
        if C['bad'] <= 10:
            print("ANSWERS DIFFER", n, allcols, k, "mine", a1, "fast", a2)
        return
    if a1:
        C['yes'] += 1
        # my filling, judged by bookworm.fast (no level-k blank left => statement S_{k-1})
        filled1 = S.apply_filling(allcols, f1)
        if k >= 2:
            ok = F.solve_fast(to_proj(n, filled1), k)[0]
        else:
            ok = R.is_valid(to_proj(n, filled1), {})
        C['fill_mine'] += 1
        if not ok:
            C['fill_mine_bad'] += 1
            if C['fill_mine_bad'] <= 10:
                print("MY FILLING REJECTED BY fast", n, allcols, k, f1)
        # fast's filling, judged by my implementation
        if k >= 2:
            assert f2 is not None
            assert set(f2) == {(i, r) for i, col in enumerate(allcols) for r, c in enumerate(col) if c == -k}
            assert all(0 <= v < n for v in f2.values())
            filled2 = S.apply_filling(allcols, f2)
            C['fill_fast'] += 1
            if not S.statement5(n, filled2, k - 1):
                C['fill_fast_bad'] += 1
                if C['fill_fast_bad'] <= 10:
                    print("fast's FILLING REJECTED BY MINE", n, allcols, k, f2)
        else:
            C['fast_no_witness_k1'] += (f2 is None)


def newC():
    return dict(n=0, bad=0, yes=0, fill_mine=0, fill_mine_bad=0, fill_fast=0, fill_fast_bad=0, fast_no_witness_k1=0)


def test_e(seed, N=30000, tlimit=480):
    rng = random.Random(seed)
    C = newC()
    t0 = time.time()
    perk = {}
    while C['n'] < N and time.time() - t0 < tlimit:
        k = rng.randint(1, 5)
        kind = rng.random()
        if kind < 0.6:
            n = rng.choice(BASES_BIG[:5] + [rng.getrandbits(60) | (1 << 59) for _ in range(3)])
        elif kind < 0.8:
            n = rng.choice(BASES_BIG)
        else:
            n = rng.randint(2, 200)
        m = rng.choice([1, 2, 3, 5, 8, 13, 30, 60]) if rng.random() < 0.97 else rng.choice([300, 1000])
        sp = special_digits(n) if rng.random() < 0.6 else None
        allcols = rand_instance(rng, n, m, k, rng.choice([0.15, 0.3, 0.5, 0.7]), digits=sp, planted=rng.random() < 0.5)
        cross_one(n, allcols, k, C)
        perk[k] = perk.get(k, 0) + 1
        if C['n'] % 5000 == 0:
            print("  ", C, "%.0fs" % (time.time() - t0), flush=True)
    print("(e) mine vs bookworm.fast.solve_fast, huge bases, seed %d: %s; per level %s" % (seed, C, perk))


# ---- (f) adversarial instances ------------------------------------------------------
def adversarial_column(rng, n, k, pattern=None):
    """a column whose written digits make x_i (or x_i + L, x_i + U) hit an end point of a
    piece of beta_{k-1} (or of beta_1 for k = 1), or a neighbour of one."""
    for _ in range(50):
        pat = pattern or tuple(rng.choice([0, 0, 0] + list(range(1, k + 1))) for _ in range(3))
        col = [(-l if l else 0) for l in pat]
        wr = [r for r in range(3) if pat[r] == 0]
        if not wr:
            return tuple(col)
        j = max(k - 1, 1)
        ps = S.column_pieces(n, tuple(col), j)
        p, q = S.shape(tuple(col), k) if k >= 2 else (0, 0)
        r_, L, U = S.rLU(n, p, q)
        ends = [e for lo, hi, v in ps for e in (lo, hi) if e is not None] + [-1, 0, n - 1, n]
        target = rng.choice(ends) + rng.choice([-1, 0, 0, 0, 1]) - rng.choice([0, L, U])
        # choose written digits with signed sum = target
        wa = [r for r in wr if r < 2]
        ws = 2 in wr
        s = rng.choice(special_digits(n)) if ws else 0
        if ws and not wa:
            s = -target
            if not (0 <= s < n):
                continue
            col[2] = s
            return tuple(col)
        need = target + s
        if len(wa) == 1:
            if not (0 <= need < n):
                if ws and 0 <= -target < n and rng.random() < 0.5:
                    col[2] = -target; col[wa[0]] = 0
                    return tuple(col)
                if ws:
                    # adjust s so that need is a digit
                    y = rng.choice(special_digits(n)); s = y - target
                    if 0 <= s < n:
                        col[2] = s; col[wa[0]] = y
                        return tuple(col)
                continue
            col[wa[0]] = need
        else:
            lo_y = max(0, need - (n - 1)); hi_y = min(n - 1, need)
            if lo_y > hi_y:
                if ws:
                    y = rng.choice(special_digits(n)); y2 = rng.choice(special_digits(n)); s = y + y2 - target
                    if 0 <= s < n:
                        col[0], col[1], col[2] = y, y2, s
                        return tuple(col)
                continue
            y = rng.choice([lo_y, hi_y, rng.randint(lo_y, hi_y)])
            col[wa[0]] = y; col[wa[1]] = need - y
        if ws:
            col[2] = s
        return tuple(col)
    return tuple((-l if l else rng.randrange(n)) for l in pat)


def adversarial_instance(rng, n, m, k):
    cols = [adversarial_column(rng, n, k) for _ in range(m)]
    r = rng.random()
    top = 0 if r < 0.35 else (1 if r < 0.7 else -rng.randint(1, k))
    return cols + [(0, 0, top)]


def test_f1(seed, N=6000, tlimit=420):
    """adversarial, moderate bases: mine and bookworm.fast against the digit-enumerating
    ref_impl.Tower (and against the definition when small enough)."""
    rng = random.Random(seed)
    n_done = bad = bf = bfbad = yes = 0
    t0 = time.time()
    while n_done < N and time.time() - t0 < tlimit:
        k = rng.randint(1, 4)
        n = rng.choice([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 20, 25, 32, 40])
        m = rng.randint(1, 4)
        allcols = adversarial_instance(rng, n, m, k)
        if any(sum(1 for c in col if c < 0) == 3 for col in allcols) and n > 25:
            continue
        want = RI.tower_decide(n, allcols, k)
        a1 = S.solve5(n, allcols, k)
        a2 = F.solve_fast(to_proj(n, allcols), k)[0]
        n_done += 1
        yes += want
        if a1 != want or a2 != want:
            bad += 1
            if bad <= 10:
                print("ADVERSARIAL MISMATCH", n, allcols, k, "tower", want, "mine", a1, "fast", a2)
        if n ** nblanks(allcols) <= 100000:
            bf += 1
            if S.brute(n, allcols, k) != want:
                bfbad += 1
                if bfbad <= 10:
                    print("TOWER vs DEFINITION MISMATCH", n, allcols, k)
        if n_done % 1000 == 0:
            print("  ", n_done, "bad", bad, "%.0fs" % (time.time() - t0), flush=True)
    print("(f1) adversarial, bases 2..40, seed %d: %d instances (%d yes); mismatches of mine/fast with ref_impl.Tower: %d; "
          "%d of them also checked against the definition, mismatches %d" % (seed, n_done, yes, bad, bf, bfbad))


def test_f2(seed, N=30000, tlimit=420):
    """adversarial, huge bases: mine vs bookworm.fast, fillings checked crosswise."""
    rng = random.Random(seed)
    C = newC()
    t0 = time.time()
    while C['n'] < N and time.time() - t0 < tlimit:
        k = rng.randint(1, 5)
        n = rng.choice(BASES_BIG + [rng.getrandbits(60) | (1 << 59), 41, 97, 1000])
        m = rng.choice([1, 2, 3, 4, 6, 10, 25])
        allcols = adversarial_instance(rng, n, m, k)
        cross_one(n, allcols, k, C)
        if C['n'] % 5000 == 0:
            print("  ", C, "%.0fs" % (time.time() - t0), flush=True)
    print("(f2) adversarial, huge bases, mine vs bookworm.fast, seed %d: %s" % (seed, C))


def test_f3():
    """single columns, EVERY x: for every pattern of cells (levels 0..k) and EVERY choice of
    written digits, the one-column instance (plus boundary column with top 0, 1 or blank),
    bases 2..9: mine and fast against the definition.  This puts e on every possible value."""
    total = bad = 0
    t0 = time.time()
    for n in range(2, 10):
        for k in range(1, 5):
            if n >= 7 and k == 4:
                continue
            cells = list(range(n)) + [-j for j in range(1, k + 1)]
            for col in product(cells, repeat=3):
                for top in [0, 1] + [-j for j in range(1, k + 1)]:
                    allcols = [col, (0, 0, top)]
                    want = S.brute(n, allcols, k)
                    a1 = S.solve5(n, allcols, k)
                    a2 = F.solve_fast(to_proj(n, allcols), k)[0]
                    total += 1
                    if a1 != want or a2 != want:
                        bad += 1
                        if bad <= 10:
                            print("ONE-COLUMN MISMATCH", n, allcols, k, want, a1, a2)
        print("  base", n, "cumulative", total, "bad", bad, "%.0fs" % (time.time() - t0), flush=True)
    print("(f3) all one-column instances, bases 2..9, levels 1..4: %d instances, %d mismatches" % (total, bad))


# ---- operation counts and scaling ---------------------------------------------------
def test_ops():
    """number of evaluations of the Lemma 5 formula needed for one column (bookworm.fast),
    as a function of the base: must not depend on n."""
    orig = F.capped_hits
    cnt = [0]
    def counting(*a):
        cnt[0] += 1
        return orig(*a)
    F.capped_hits = counting
    try:
        for n in [2, 3, 5, 8, 10, 100, 10**6, 10**18, 10**100, 2**521 - 1]:
            worst = 0; worstcol = None; tot = 0
            for pat in product(range(0, 4), repeat=3):
                col = tuple(-l if l else 0 for l in pat)
                cnt[0] = 0
                fast_pieces(n, col, 3)
                tot += cnt[0]
                if cnt[0] > worst:
                    worst, worstcol = cnt[0], col
            print("base ~2^%d: Lemma-5 evaluations for beta_3, worst column %s: %d; sum over the 64 patterns: %d"
                  % (n.bit_length(), worstcol, worst, tot))
    finally:
        F.capped_hits = orig


def test_scale():
    """time of bookworm.fast.solve_fast and of mine as a function of the number of columns,
    base 10^18, level 3, a level-3 blank in every column (so that the filling is long)."""
    rng = random.Random(1)
    n = 10**18
    for m in [1000, 2000, 4000, 8000, 16000, 32000]:
        # planted addition, in every column: one addend is a level-3 blank, the sum a level-1 blank
        allcols = []
        for i in range(m):
            allcols.append((-3, rng.randrange(n), -1 if i % 2 else -2))
        allcols.append((0, 0, 0))
        t = time.time(); a1 = S.solve5(n, allcols, 3, witness=True)[0]; t1 = time.time() - t
        inst = to_proj(n, allcols)
        t = time.time(); a2, w2 = F.solve_fast(inst, 3); t2 = time.time() - t
        print("m = %6d: mine %.3fs (answer %s), bookworm.fast %.3fs (answer %s), time/m fast: %.2e"
              % (m, t1, a1, t2, a2, t2 / m), flush=True)


def test_bigbase():
    """float infinity mixed with big integers: bases beyond the range of a float."""
    for bits in [60, 512, 1000, 1023, 1024, 1025, 1100, 4000]:
        n = 2 ** bits + 1
        allcols = [(-2, 5, -1), (n - 1, -1, -2), (0, 0, -1)]
        mine = S.solve5(n, allcols, 2)
        try:
            theirs = F.solve_fast(to_proj(n, allcols), 2)[0]
        except Exception as ex:
            theirs = "EXCEPTION %s: %s" % (type(ex).__name__, ex)
        print("base 2^%d + 1: mine %s, bookworm.fast %s" % (bits, mine, theirs))


if __name__ == "__main__":
    which = sys.argv[1]
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    {'pieces': test_pieces, 'exact': test_exact, 'ops': test_ops, 'scale': test_scale,
     'bigbase': test_bigbase, 'f3': test_f3}.get(which, lambda: None)()
    if which == 'e':
        test_e(seed)
    elif which == 'f1':
        test_f1(seed)
    elif which == 'f2':
        test_f2(seed)
