"""Round-2 referee: do my tests have teeth?  Plant small errors into my own implementation
and count how many of a fixed set of small instances then disagree with the definition.
Also: is anything in Lemma 5 / Lemma 6 / step 2 redundant?"""
import sys, os, random
from itertools import product
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.dirname(HERE))
import section5_impl as S
from section5_test_abcd import all_small, rand_instance, nblanks

# fixed test set: exhaustive tiny + 4000 random, answers by the definition
rng = random.Random(99)
tests = []
for (n, m, kmax) in [(2, 1, 3), (3, 1, 3), (2, 2, 2)]:
    for k in range(1, kmax + 1):
        for n_, allcols in all_small(n, m, k, [0, 1] + [-j for j in range(1, k + 1)]):
            tests.append((n, allcols, k))
while len(tests) < 26000:
    k = rng.randint(1, 4); n = rng.randint(2, 9); m = rng.randint(1, 3)
    allcols = rand_instance(rng, n, m, k, rng.choice([0.4, 0.6]), planted=rng.random() < 0.5)
    if n ** nblanks(allcols) <= 20000:
        tests.append((n, allcols, k))
truth = [S.brute(n, a, k) for n, a, k in tests]

def run(label):
    S._PIECE_CACHE.clear()
    bad = 0; first = None
    for (n, a, k), t in zip(tests, truth):
        try:
            g = S.solve5(n, a, k)
        except Exception as ex:
            g = "exc"
        if g != t:
            bad += 1
            if first is None:
                first = (n, a, k, "definition", t, "mutant", g)
    print("%-78s wrong on %5d of %d   first: %s" % (label, bad, len(tests), first), flush=True)

run("unmodified")
orig_l5 = S.lemma5
orig_vm = S.values_meeting
orig_np = S.next_pieces

def m1(r, L, U, lo, hi, x):          # end values count 2 instead of 1
    v = orig_l5(r, L, U, lo, hi, x)
    left = None if lo is None else lo - U; right = None if hi is None else hi - L
    if (left is not None and x == left) or (right is not None and x == right):
        return 2 if r >= 1 else 1
    return v
S.lemma5 = m1; run("M1 Lemma 5: value 2 at x = lo-U and x = hi-L (r >= 1)"); S.lemma5 = orig_l5

def m2(r, L, U, lo, hi, x):          # r = 1, lo < hi counted as 1
    v = orig_l5(r, L, U, lo, hi, x)
    return 1 if (v == 2 and r == 1) else v
S.lemma5 = m2; run("M2 Lemma 5: r = 1 and lo < hi gives 1 inside"); S.lemma5 = orig_l5

def m3(r, L, U, lo, hi, x):          # r = 1, lo = hi counted as 2
    v = orig_l5(r, L, U, lo, hi, x)
    left = None if lo is None else lo - U; right = None if hi is None else hi - L
    if v == 1 and r == 1 and left is not None and right is not None and left < x < right:
        return 2
    return v
S.lemma5 = m3; run("M3 Lemma 5: r = 1 and lo = hi gives 2 inside"); S.lemma5 = orig_l5

def m4(r, L, U, lo, hi, x):          # left end shifted by one
    return orig_l5(r, L, U, None if lo is None else lo + 1, hi, x) if (lo is None or hi is None or lo < hi) else orig_l5(r, L, U, lo, hi, x)
S.lemma5 = m4; run("M4 Lemma 5: lo replaced by lo+1 when lo < hi"); S.lemma5 = orig_l5

def m5(pieces, A, B):                # step 2 with a range too short by one at the top
    return orig_vm(pieces, A, B - 1) if B > A else orig_vm(pieces, A, B)
S.values_meeting = m5; run("M5 step 2: [x+L, x+U-1] instead of [x+L, x+U]"); S.values_meeting = orig_vm

def m6(pieces, A, B):                # step 2 with a range too long by one
    return orig_vm(pieces, A, B + 1)
S.values_meeting = m6; run("M6 step 2: [x+L, x+U+1] instead of [x+L, x+U]"); S.values_meeting = orig_vm

# M7: keep the value "none" as an ordinary value at level 1 (the note says: leave it out)
src = open(os.path.join(HERE, "section5_impl.py")).read()
def variant(repls, label):
    code = src
    for a, b in repls:
        assert a in code, a
        code = code.replace(a, b)
    ns = {}
    exec(compile(code, "variant", "exec"), ns)
    bad = 0; first = None
    for (n, a, k), t in zip(tests, truth):
        try:
            g = ns['solve5'](n, a, k)
        except Exception as ex:
            g = "exc " + type(ex).__name__
        if g != t:
            bad += 1
            if first is None:
                first = (n, a, k, "definition", t, "variant", g)
    print("%-78s wrong on %5d of %d   first: %s" % (label, bad, len(tests), first), flush=True)

# M8: at levels >= 2 ALSO drop the dead behaviour (empty function) -- is the text's choice
#     (drop "none" at level 1 only) the only correct one?
variant([("""            c = lemma5(r, L, U, lo, hi, x)
            if c:
                acc[b] = acc.get(b, 0) + c
        out.append((a, b2, frozenset((b, cap(c)) for b, c in acc.items())))""",
          """            c = lemma5(r, L, U, lo, hi, x)
            if c and not (level >= 2 and b == frozenset()):
                acc[b] = acc.get(b, 0) + c
        out.append((a, b2, frozenset((b, cap(c)) for b, c in acc.items())))""")],
        "M8 variant: dead (all-zero) behaviours are also left out at levels >= 2")

# M9: no break point at lo-U+1 and hi-L+1 (only lo-U and hi-L)
variant([("""            bps.add(lo - U)
            bps.add(lo - U + 1)""", """            bps.add(lo - U)"""),
         ("""            bps.add(hi - L)
            bps.add(hi - L + 1)""", """            bps.add(hi - L + 1)""")],
        "M9 variant: break points lo-U and hi-L+1 only (2 per piece instead of 4)")

# M10: acceptance at the end ignores the boundary column
variant([("    for i, col in enumerate(allcols):\n        x = written_sum(col)\n        ps = column_pieces(n, col, k - 1, merge)",
          "    for i, col in enumerate(allcols):\n        if i == len(allcols) - 1 and col[2] == 0: continue\n        x = written_sum(col)\n        ps = column_pieces(n, col, k - 1, merge)")],
        "M10 variant: boundary column (0,0,0) skipped for k >= 2")
