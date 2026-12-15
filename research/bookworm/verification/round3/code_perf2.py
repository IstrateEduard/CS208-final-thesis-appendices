"""Round 3 / code lens: (a) restoration.solve at level 1 still copies the stored filling
(dict(example[cin])) once per column and carry -> quadratic in the number of columns;
(b) where the memory of solve_fast goes (profile cache keyed by the whole column)."""
import time, random, tracemalloc, sys
import code_common as C
from code_perf import gen

rng = random.Random(5)
print("(a) restoration.solve, level 1, base 2, every cell a level-1 blank (so the filling grows by 3 cells per column)")
for m in (5000, 10000, 20000, 40000, 80000):
    cols = [(-1, -1, -1)] * m + [(0, 0, -1)]
    inst = C.to_inst(2, cols)
    t = time.perf_counter(); got, w = C.proj.solve(inst, 1); dt = time.perf_counter() - t
    ok = C.check_filling(2, cols, 1, w, None)
    t = time.perf_counter(); got3, w3 = C.projfast.solve_fast(inst, 1); dt3 = time.perf_counter() - t
    ok3 = C.check_filling(2, cols, 1, w3, None)
    print(f"  m={m:6d}: restoration.solve {dt:7.3f} s = {1e6*dt/m:7.1f} us/column (filling valid {ok});  "
          f"solve_fast {dt3:6.3f} s = {1e6*dt3/m:5.1f} us/column (filling valid {ok3})", flush=True)

print("(b) solve_fast memory, base 10^18, k = 3, dense, 16,000 columns")
cols = gen(rng, 10 ** 18, 16000, 3, "dense")
inst = C.to_inst(10 ** 18, cols)
tracemalloc.start()
f = C.projfast.Fast(inst, 3)
for col in f.cols:
    f.profile(col)
cur, peak = tracemalloc.get_traced_memory()
tracemalloc.stop()
patterns = {tuple(c if c[0] == "b" else "d" for c in col) for col in f.cols}
print(f"  profile cache alone: {cur/1e6:.1f} MB for {len(f.profile_cache)} cached columns; "
      f"distinct blank patterns among them: {len(patterns)}")
tracemalloc.start()
C.projfast.solve_fast(inst, 3)
cur, peak = tracemalloc.get_traced_memory()
tracemalloc.stop()
print(f"  whole solve_fast: peak {peak/1e6:.1f} MB")
