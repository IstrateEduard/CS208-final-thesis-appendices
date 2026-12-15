"""Round 3 / code lens, check 4: is the growth of R_i seen in code_perf4.py a property of the
algorithm (Section 4.4 / Corollary of Section 5.2) or of bookworm/fast.py?  Same instances
(seed 77, variant "dense", k = 4): fast.py against section5_impl.solve5 (base 10^18) and, at
base 4, fast.py against restoration.solve and the round-1 referee's Tower."""
import time, random
import code_common as C
from code_perf import gen

rng = random.Random(77)
for m in (125, 250, 500, 1000):
    cols = gen(rng, 10 ** 18, m, 4, "dense")
    st = {}
    a = C.projfast.solve_fast(C.to_inst(10 ** 18, cols), 4, st)[0]
    st2 = {}
    t = time.perf_counter(); b = C.s5.solve5(10 ** 18, cols, 4, stats=st2); dt = time.perf_counter() - t
    print(f"base 10^18, k=4, m={m:5d}: fast.py answer {a}, largest R_i {st['widest_reachable_set']}; "
          f"section5_impl answer {b}, largest R_i {st2['R']} ({dt:.2f} s)", flush=True)
rng = random.Random(77)
for m in (125, 250, 500):
    cols = gen(rng, 4, m, 4, "dense")
    inst = C.to_inst(4, cols)
    st = {}
    t = time.perf_counter(); a = C.projfast.solve_fast(inst, 4, st)[0]; d1 = time.perf_counter() - t
    st2 = {}
    t = time.perf_counter(); b = C.proj.solve(inst, 4, st2)[0]; d2 = time.perf_counter() - t
    T = C.ref.Tower(4, cols, 4)
    t = time.perf_counter(); c = T.decide(); d3 = time.perf_counter() - t
    print(f"base 4,     k=4, m={m:5d}: fast.py {a}, R {st['widest_reachable_set']} ({d1:.2f} s); restoration.solve {b}, "
          f"R {st2['widest_reachable_set']} ({d2:.2f} s); round-1 Tower {c}, R {T.max_R} ({d3:.2f} s)", flush=True)
