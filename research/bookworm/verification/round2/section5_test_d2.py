"""Round-2 referee test (d), second part: columns with THREE blanks in bases 41..80 against the
digit-enumerating ref_impl.Tower (slow: n^3 fillings per column), few instances."""
import sys, os, random, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.dirname(HERE)); sys.path.insert(0, os.path.abspath(os.path.join(HERE, "..", "..", "..", "..")))
import section5_impl as S
import ref_impl as RI
from section5_test_ef import to_proj, F
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
t0 = time.time(); done = bad = yes = 0
while time.time() - t0 < 400:
    n = rng.choice([41, 47, 53, 64, 79, 80])
    k = rng.randint(1, 4)
    levels = [rng.randint(1, k) for _ in range(3)]
    col3 = tuple(-l for l in levels)
    other = tuple(rng.choice([0, 1, n - 1, n - 2, rng.randrange(n), -rng.randint(1, k)]) for _ in range(3))
    cols = [col3, other] if rng.random() < 0.5 else [other, col3]
    if rng.random() < 0.3:
        cols = [col3]
    top = rng.choice([0, 1, -rng.randint(1, k)])
    allcols = cols + [(0, 0, top)]
    want = RI.tower_decide(n, allcols, k)
    a1 = S.solve5(n, allcols, k)
    a2 = F.solve_fast(to_proj(n, allcols), k)[0]
    done += 1; yes += want
    if a1 != want or a2 != want:
        bad += 1
        print("MISMATCH", n, allcols, k, "tower", want, "mine", a1, "fast", a2, flush=True)
    if done % 20 == 0:
        print("  ", done, "bad", bad, "%.0fs" % (time.time() - t0), flush=True)
print("(d2) three-blank columns, bases 41..80, vs ref_impl.Tower: %d instances (%d yes), %d mismatches of mine or bookworm.fast" % (done, yes, bad))
