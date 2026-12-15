"""Round-2 referee tests (a)-(d) of my own Section 5 implementation (section5_impl.py).
Run BEFORE reading bookworm/fast.py.   usage: python3 section5_test_abcd.py a|b|c1|c2|d [seed]
"""
import sys, os, random, time
from itertools import product
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.dirname(HERE))
import section5_impl as S
import ref_impl as RI


def test_a():
    """Lemma 5 against enumeration."""
    total = bad = 0
    for n in range(2, 8):
        for p in range(3):
            for q in range(2):
                r, L, U = S.rLU(n, p, q)
                dv = S.dvalues_enum(n, p, q)
                from collections import Counter
                fc = sorted(Counter(dv).items())
                rng = range(-3 * n - 4, 3 * n + 5)
                ends_lo = [None] + list(rng)
                ends_hi = list(rng) + [None]
                for lo in ends_lo:
                    for hi in ends_hi:
                        if lo is not None and hi is not None and lo > hi:
                            continue
                        for x in rng:
                            h = sum(c for d, c in fc if (lo is None or lo <= x + d) and (hi is None or x + d <= hi))
                            got = S.lemma5(r, L, U, lo, hi, x)
                            total += 1
                            if got != S.cap(h):
                                bad += 1
                                if bad <= 10:
                                    print("LEMMA5 MISMATCH", n, p, q, lo, hi, x, "enum", h, "formula", got)
        print("  base", n, "done; cumulative cases", total, "mismatches", bad, flush=True)
    print("(a) Lemma 5: %d cases, %d mismatches" % (total, bad))


def test_b(maxlev=4, bases=range(2, 8)):
    """beta_j (pieces by Lemma 6) against the definition 5.2 by enumeration, for every
    pattern of cells with levels 1..maxlev, every j <= maxlev, merge and no-merge."""
    total = bad = 0
    maxp = {}
    for n in bases:
        for pat in product(range(0, maxlev + 1), repeat=3):
            col = tuple(-l if l else 0 for l in pat)   # written digit value is irrelevant: x is free
            cache = {}
            for j in range(0, maxlev + 1):
                psm = S.column_pieces(n, col, j, merge=True)
                psn = S.column_pieces(n, col, j, merge=False)
                maxp[j] = max(maxp.get(j, 0), len(psm))
                # coverage / ordering sanity
                for ps in (psm, psn):
                    assert ps[0][0] is None and ps[-1][1] is None
                    for (l1, h1, _), (l2, h2, _) in zip(ps, ps[1:]):
                        assert h1 + 1 == l2, (n, col, j, ps)
                for x in range(-4 * n - 6, 4 * n + 7):
                    want = S.beta_enum(n, col, j, x, cache)
                    for ps in (psm, psn):
                        got = S.piece_value(ps, x)
                        total += 1
                        if got != want:
                            bad += 1
                            if bad <= 10:
                                print("BETA MISMATCH n", n, "col", col, "j", j, "x", x)
        print("  base", n, "done; cases", total, "mismatches", bad, "max merged pieces per level", maxp, flush=True)
    print("(b) behaviours: %d cases, %d mismatches" % (total, bad))


def all_small(n, m, k, tops):
    cells = list(range(n)) + [-j for j in range(1, k + 1)]
    for cols in product(product(cells, repeat=3), repeat=m):
        for top in tops:
            yield n, list(cols) + [(0, 0, top)]


def check_instance(n, allcols, k, counters, ref=None):
    want = S.brute(n, allcols, k) if ref is None else ref
    got, f = S.solve5(n, allcols, k, witness=True)
    got2 = S.solve5(n, allcols, k, merge=False)
    counters['n'] += 1
    if got != want or got2 != want:
        counters['bad'] += 1
        if counters['bad'] <= 10:
            print("MISMATCH", n, allcols, k, "want", want, "got", got, got2)
    if got:
        counters['yes'] += 1
        filled = S.apply_filling(allcols, f)
        # check the filling: statement S_{k-1} by the definition = level-k problem on the
        # filled instance (no level-k blank left)
        ok = S.brute(n, filled, k) if k >= 2 else RI.valid_carry(n, filled)
        if k == 1:
            ok = ok and all(c >= 0 for col in filled for c in col)
        counters['fill'] += 1
        if not ok:
            counters['fillbad'] += 1
            if counters['fillbad'] <= 10:
                print("BAD FILLING", n, allcols, k, f)


def test_c1():
    """exhaustive small instances against my brute force (and ref_impl.bf_literal as a check
    of the brute force)."""
    C = dict(n=0, bad=0, yes=0, fill=0, fillbad=0)
    bfbad = 0
    t0 = time.time()
    for (n, m, kmax) in [(2, 1, 4), (2, 2, 3), (3, 1, 4), (4, 1, 3), (3, 2, 2)]:
        for k in range(1, kmax + 1):
            tops = [0, 1] + [-j for j in range(1, k + 1)]
            for n_, allcols in all_small(n, m, k, tops):
                want = S.brute(n, allcols, k)
                lit = RI.bf_literal(n, allcols, k)
                if lit != want:
                    bfbad += 1
                    if bfbad < 5:
                        print("BRUTE FORCES DISAGREE", n, allcols, k, want, lit)
                check_instance(n, allcols, k, C, ref=want)
            print("  n=%d m=%d k=%d cumulative %s (%.0fs)" % (n, m, k, C, time.time() - t0), flush=True)
    print("(c1) exhaustive: %s; my brute force vs ref_impl.bf_literal disagreements: %d" % (C, bfbad))


def rand_cell(rng, n, k, pblank, digits=None):
    if rng.random() < pblank:
        return -rng.randint(1, k)
    if digits:
        return rng.choice(digits)
    return rng.randrange(n)


def rand_instance(rng, n, m, k, pblank, digits=None, planted=False):
    if planted:
        A = [rng.randrange(n) for _ in range(m)]
        B = [rng.randrange(n) for _ in range(m)]
        cols = []
        c = 0
        for a, b in zip(A, B):
            t = a + b + c
            cols.append([a, b, t % n])
            c = t // n
        cols.append([0, 0, c])
        out = []
        for i, col in enumerate(cols):
            col2 = [(-rng.randint(1, k) if rng.random() < pblank else v) for v in col]
            if i == m:
                col2[0] = col2[1] = 0
            out.append(tuple(col2))
        return out
    cols = [tuple(rand_cell(rng, n, k, pblank, digits) for _ in range(3)) for _ in range(m)]
    r = rng.random()
    top = 0 if r < 0.35 else (1 if r < 0.7 else -rng.randint(1, k))
    return cols + [(0, 0, top)]


def nblanks(allcols):
    return sum(1 for col in allcols for c in col if c < 0)


def test_c2(seed, N=36000):
    rng = random.Random(seed)
    C = dict(n=0, bad=0, yes=0, fill=0, fillbad=0)
    per = {}
    t0 = time.time()
    while C['n'] < N:
        k = rng.randint(1, 4)
        n = rng.randint(2, 12)
        m = rng.randint(1, 4)
        allcols = rand_instance(rng, n, m, k, rng.choice([0.3, 0.5, 0.7]), planted=rng.random() < 0.5)
        if n ** nblanks(allcols) > 300000:
            continue
        check_instance(n, allcols, k, C)
        per[(k, n)] = per.get((k, n), 0) + 1
        if C['n'] % 6000 == 0:
            print("  ", C, "%.0fs" % (time.time() - t0), flush=True)
    print("(c2) random vs definition, seed %d: %s" % (seed, C))
    print("     per level:", {k: sum(v for (kk, nn), v in per.items() if kk == k) for k in range(1, 5)})
    print("     per base:", {n: sum(v for (kk, nn), v in per.items() if nn == n) for n in range(2, 13)})


def test_d(seed, N=3000, tlimit=420):
    """against the digit-enumerating Section 4 implementation of the round-1 referee
    (ref_impl.Tower), bases 13..80."""
    rng = random.Random(seed)
    n_done = bad = yes = fillbad = 0
    t0 = time.time()
    perk = {}
    while n_done < N and time.time() - t0 < tlimit:
        k = rng.randint(1, 4)
        n = rng.choice([13, 16, 17, 23, 31, 32, 40, 47, 59, 64, 71, 79, 80])
        m = rng.randint(1, 5)
        special = [0, 1, 2, n - 3, n - 2, n - 1, n // 2, (n - 1) // 2] if rng.random() < 0.5 else None
        allcols = rand_instance(rng, n, m, k, rng.choice([0.25, 0.4, 0.55]), digits=special,
                                planted=rng.random() < 0.4)
        # keep the enumeration affordable: at most 2 blanks per column for n > 40, and
        # 3-blank columns only below
        if any(sum(1 for c in col if c < 0) == 3 for col in allcols) and n > 32:
            continue
        want = RI.tower_decide(n, allcols, k)
        got, f = S.solve5(n, allcols, k, witness=True)
        n_done += 1
        perk[k] = perk.get(k, 0) + 1
        if got != want:
            bad += 1
            if bad <= 10:
                print("MISMATCH vs Tower", n, allcols, k, "tower", want, "mine", got)
        if got:
            yes += 1
            filled = S.apply_filling(allcols, f)
            if not RI.tower_decide(n, filled, k):
                fillbad += 1
                if fillbad <= 10:
                    print("BAD FILLING (Tower)", n, allcols, k, f)
        if n_done % 500 == 0:
            print("  ", n_done, "bad", bad, "yes", yes, "fillbad", fillbad, "%.0fs" % (time.time() - t0), flush=True)
    print("(d) vs ref_impl.Tower, bases 13..80, seed %d: %d instances (%d yes), %d mismatches, %d bad fillings; per level %s"
          % (seed, n_done, yes, bad, fillbad, perk))


if __name__ == "__main__":
    which = sys.argv[1]
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    if which == 'a':
        test_a()
    elif which == 'b':
        test_b()
    elif which == 'c1':
        test_c1()
    elif which == 'c2':
        test_c2(seed)
    elif which == 'd':
        test_d(seed)
