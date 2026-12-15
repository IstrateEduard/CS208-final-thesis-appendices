"""Round 3 / code lens, check 4: how the set R_i (and with it time and memory of solve_fast) grows
with the number of columns when EVERY column has a level-k blank and each other cell is a blank
of a random level 1..k with probability 1/2 (variant "dense" of code_perf.py).
The Fast object is captured through a subclass set in memory; bookworm/fast.py is not changed.

usage: python3 code_perf4.py k base [max_seconds_per_run]
"""
import sys, time, random
import code_common as C
from code_perf import gen

k = int(sys.argv[1])
n = eval(sys.argv[2])
limit = float(sys.argv[3]) if len(sys.argv) > 3 else 40.0
held = []
Orig = C.projfast.Fast


class Capture(Orig):
    def __init__(self, inst, kk):
        super().__init__(inst, kk)
        held[:] = [self]


C.projfast.Fast = Capture
rng = random.Random(77)
m = 125
prev = None
while m <= 64000:
    cols = gen(rng, n, m, k, "dense")
    inst = C.to_inst(n, cols)
    st = {}
    t = time.perf_counter()
    got, w = C.projfast.solve_fast(inst, k, st)
    dt = time.perf_counter() - t
    ok = "-"
    if got:
        ok = C.structure_ok(n, cols, k, w) and (C.s5.statement5(n, C.apply(cols, w), k - 1) if m <= 2000 else "structure only")
    ratio = "" if prev is None else f"  time ratio {dt/prev:5.2f}"
    prev = dt
    print(f"k={k} base {sys.argv[2]:8s} m={m:6d}: {dt:8.3f} s = {1e6*dt/m:9.1f} us/column, largest R_i {st['widest_reachable_set']:6d}, "
          f"apply memo {len(held[0].apply_memo):8d} entries, answer {got}, filling ok {ok}{ratio}", flush=True)
    if dt > limit:
        print("   stopped: the next size would take too long", flush=True)
        break
    m *= 2
