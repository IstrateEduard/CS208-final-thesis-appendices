"""Round-2 referee: the uniqueness test (S_1) and the statements S_j, digit-free, against counting.
1. bookworm.fast.has_unique_solution_fast and my statement5(.,.,1) vs exact count of solutions (ref_impl.count_solutions_dp == 1), small bases
2. my statement5(n, inst, j) vs bookworm's brute_exactly_one for j = 1..3 (small) and vs
   the digit-free bookworm code path (solve_fast on an instance without level-(j+1) blanks) for huge bases."""
import sys, os, random
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.dirname(HERE)); sys.path.insert(0, os.path.abspath(os.path.join(HERE, "..", "..", "..", "..")))
import section5_impl as S
import ref_impl as RI
from section5_test_ef import to_proj, F, R, BASES_BIG, special_digits
from section5_test_abcd import rand_instance, nblanks
rng = random.Random(77)
n1 = bad1 = uniq = 0
while n1 < 8000:
    n = rng.randint(2, 30); m = rng.randint(1, 6)
    allcols = rand_instance(rng, n, m, 1, rng.choice([0.2, 0.4, 0.6]), planted=rng.random() < 0.7)
    want = RI.count_solutions_dp(n, allcols) == 1
    a = F.has_unique_solution_fast(to_proj(n, allcols)); b = S.statement5(n, allcols, 1)
    n1 += 1; uniq += want
    if a != want or b != want:
        bad1 += 1; print("UNIQUE MISMATCH", n, allcols, want, a, b)
print("1. uniqueness test: %d instances (%d unique), mismatches %d" % (n1, uniq, bad1))
n2 = bad2 = yes2 = 0
while n2 < 6000:
    j = rng.randint(1, 3); n = rng.randint(2, 8); m = rng.randint(1, 3)
    allcols = rand_instance(rng, n, m, j, rng.choice([0.3, 0.5]), planted=rng.random() < 0.6)
    if n ** nblanks(allcols) > 20000: continue
    want = R.brute_exactly_one(to_proj(n, allcols), j)
    got = S.statement5(n, allcols, j)
    n2 += 1; yes2 += want
    if got != want:
        bad2 += 1; print("S_j MISMATCH", n, allcols, j, want, got)
print("2a. S_j digit-free (mine) vs bookworm brute_exactly_one: %d instances (%d true), mismatches %d" % (n2, yes2, bad2))
n3 = bad3 = yes3 = 0
while n3 < 6000:
    j = rng.randint(1, 4); n = rng.choice(BASES_BIG); m = rng.choice([1, 2, 4, 9, 20])
    allcols = rand_instance(rng, n, m, j, rng.choice([0.1, 0.25, 0.5]), digits=special_digits(n) if rng.random() < 0.5 else None, planted=rng.random() < 0.7)
    a = S.statement5(n, allcols, j); b = F.solve_fast(to_proj(n, allcols), j + 1)[0]
    n3 += 1; yes3 += a
    if a != b:
        bad3 += 1; print("S_j HUGE MISMATCH", n, allcols, j, a, b)
print("2b. S_j, huge bases, mine vs bookworm.fast: %d instances (%d true), mismatches %d" % (n3, yes3, bad3))
