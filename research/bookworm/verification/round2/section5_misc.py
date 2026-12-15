"""Round-2 referee: small probes for the report (own implementation + bookworm.fast)."""
import sys, os
from itertools import product
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.dirname(HERE)); sys.path.insert(0, os.path.abspath(os.path.join(HERE, "..", "..", "..", "..")))
import section5_impl as S
from section5_test_ef import to_proj, F, fast_pieces

# 1. a level without blanks does not change the pieces (Lemma 6, last paragraph)
cnt = 0
for n in [2, 3, 4, 5, 7, 8, 13, 10**18]:
    for pat in product(range(0, 5), repeat=3):
        col = tuple(-l if l else 0 for l in pat)
        for j in range(1, 5):
            if S.shape(col, j) == (0, 0):
                a = S.column_pieces(n, col, j - 1); b = S.column_pieces(n, col, j)
                assert [(lo, hi) for lo, hi, _ in a] == [(lo, hi) for lo, hi, _ in b], (n, col, j)
                for (lo, hi, va), (_, _, vb) in zip(a, b):
                    want = frozenset() if (j == 1 and va is None) else frozenset({(va, 1)})
                    assert vb == want
                cnt += 1
print("1. level without blank keeps exactly the pieces (and value = indicator): %d cases, all true" % cnt)

# 2. size of the numbers: largest |finite end point| / n and |x_i + L|, |x_i + U| over all patterns
for n in [2, 3, 4, 8, 100, 10**18]:
    mx = 0; mxb = 0
    for pat in product(range(0, 4), repeat=3):
        col = tuple(-l if l else 0 for l in pat)
        for j in range(0, 4):
            for merge in (True, False):
                for lo, hi, v in S.column_pieces(n, col, j, merge):
                    for e in (lo, hi):
                        if e is not None:
                            mx = max(mx, abs(e))
    print("2. base %d: largest |end point of a piece| = %d = 2n + %d   (claimed bound 4n = %d)" % (n, mx, mx - 2 * n, 4 * n))

# 3. number of pieces: which patterns reach the maximum
for n in [5, 6, 7, 8, 10, 10**18]:
    best = {}
    for pat in product(range(0, 4), repeat=3):
        col = tuple(-l if l else 0 for l in pat)
        for j in range(0, 4):
            c = len(S.column_pieces(n, col, j))
            best.setdefault(c, []).append((col, j))
    top = max(best)
    print("3. base %d: max pieces %d, reached by (column, level): %s" % (n, top, best[top][:12]))

# 4. bookworm.fast's own statistic on one concrete instance: level 4, base 10
from bookworm import restoration as R
for n in [5, 6, 7, 8, 10, 60, 10**18]:
    allcols = [(-1, -2, -3), (1, 0, 1), (0, 0, 0)]
    st = {}
    ans = F.solve_fast(to_proj(n, allcols), 4, st)[0]
    print("4. base %d, level 4, columns [(B1, B2, B3), (1, 0, 1)], top 0: bookworm.fast answer %s, stats max_pieces = %d (mine: answer %s)"
          % (n, ans, st['max_pieces'], S.solve5(n, allcols, 4)))

# 5. unmerged construction of the proof of Lemma 6 applied literally (all 4 numbers of every
#    piece, no merging, levels without blanks keep the pieces): count vs the recursion 4M+1
for n in [2, 5, 8, 10**18]:
    worst = 0
    for pat in product(range(0, 4), repeat=3):
        col = tuple(-l if l else 0 for l in pat)
        ps = S.chi_pieces(n)
        M = len(ps)
        for j in range(1, 4):
            p, q = S.shape(col, j)
            ps2 = S.next_pieces(n, ps, p, q, j, merge=False)
            if (p, q) != (0, 0):
                assert len(ps2) <= 4 * len(ps) + 1
            ps = ps2
        worst = max(worst, len(ps))
    print("5. base %d: construction of Lemma 6 without merging gives at most %d pieces at level 3 (bound 469)" % (n, worst))
