"""Round 3 / code lens, test 4: timing of solve_fast with a level-k blank in EVERY column.

Base 10^18 (and one run each with 10^6 and 2^2000+1 to see the dependence on the base),
k = 2 and 3, m = 4,000 / 8,000 / 16,000 / 32,000 columns.
Variants:
  one    : exactly one level-k blank per column (random position), the other cells written
           digits of a correct addition;
  dense  : one level-k blank per column, each other cell a blank of level 1..k with prob 0.5;
  same   : the same column (level-k blank, written 5, level-1 blank) repeated (cache-friendly).
Each time is the best of 3 runs.  The filling is checked for structure and (for k >= 2) with
section5_impl.statement5 on the smaller sizes.

usage: python3 code_perf.py
"""
import sys, time, random, tracemalloc
import code_common as C

sys.setrecursionlimit(10000)


def gen(rng, n, m, k, variant):
    cols, carry = [], 0
    for _ in range(m):
        a, b = rng.randrange(n), rng.randrange(n)
        t = a + b + carry
        trip = [a, b, t % n]
        carry = t // n
        if variant == "same":
            cols.append((-k, 5, -1))
            continue
        pos = rng.randrange(3)
        for r in range(3):
            if r == pos:
                trip[r] = -k
            elif variant == "dense" and rng.random() < 0.5:
                trip[r] = -rng.randint(1, k)
        cols.append(tuple(trip))
    cols.append((0, 0, carry if variant != "same" else -1))
    return cols


def best_time(inst, k, reps=3):
    best = None
    out = None
    for _ in range(reps):
        st = {}
        t = time.perf_counter()
        out = C.projfast.solve_fast(inst, k, st)
        dt = time.perf_counter() - t
        best = dt if best is None else min(best, dt)
    return best, out, st


if __name__ == "__main__":
    rng = random.Random(77)
    for name, n in (("10^18", 10 ** 18), ("10^6", 10 ** 6), ("2^2000+1", 2 ** 2000 + 1)):
        for k in (2, 3):
            for variant in ("one", "dense", "same"):
                if name != "10^18" and variant != "dense":
                    continue
                row = []
                for m in (4000, 8000, 16000, 32000):
                    cols = gen(rng, n, m, k, variant)
                    inst = C.to_inst(n, cols)
                    dt, (got, w), st = best_time(inst, k)
                    ok = "-"
                    if got:
                        ok = C.structure_ok(n, cols, k, w)
                        if m <= 8000:
                            ok = ok and C.s5.statement5(n, C.apply(cols, w), k - 1)
                    row.append((m, dt))
                    print(f"base {name:9s} k={k} {variant:5s} m={m:6d}: {dt:8.3f} s  = {1e6*dt/m:7.1f} us/column   "
                          f"answer {got!s:5} filling ok: {ok}  widest {st['widest_reachable_set']:3d}  "
                          f"pieces {st['max_pieces']:2d}  distinct columns {st['distinct_columns']}", flush=True)
                ratios = [f"{row[i+1][1]/row[i][1]:.2f}" for i in range(3)]
                print(f"    time ratios when the number of columns doubles: {ratios}", flush=True)
    # level 1 and the uniqueness test, long instances
    for m in (4000, 8000, 16000, 32000):
        cols = gen(rng, 10 ** 18, m, 1, "dense")
        inst = C.to_inst(10 ** 18, cols)
        dt, (got, w), st = best_time(inst, 1)
        ok = (not got) or C.check_filling(10 ** 18, cols, 1, w, None)
        t = time.perf_counter(); u = C.projfast.exactly_one_fast(inst, 1); du = time.perf_counter() - t
        print(f"base 10^18 k=1 dense m={m:6d}: solve_fast {dt:7.3f} s = {1e6*dt/m:6.1f} us/column, answer {got}, "
              f"filling valid (integer check): {ok}; exactly_one_fast {du:7.3f} s -> {u}", flush=True)
    # memory of the back-pointers
    for m in (8000, 32000):
        cols = gen(rng, 10 ** 18, m, 3, "dense")
        inst = C.to_inst(10 ** 18, cols)
        tracemalloc.start()
        C.projfast.solve_fast(inst, 3)
        cur, peak = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        print(f"peak traced memory, base 10^18 k=3 dense m={m}: {peak/1e6:.1f} MB", flush=True)
    # restoration.solve at level 1 still copies fillings (dict(example[cin])): timing in base 10
    for m in (2000, 4000, 8000, 16000):
        cols = gen(rng, 10, m, 1, "dense")
        inst = C.to_inst(10, cols)
        t = time.perf_counter(); got, w = C.proj.solve(inst, 1); dt = time.perf_counter() - t
        t = time.perf_counter(); got3, w3 = C.projfast.solve_fast(inst, 1); dt3 = time.perf_counter() - t
        print(f"base 10 k=1 dense m={m:6d}: restoration.solve {dt:7.3f} s ({1e6*dt/m:7.1f} us/column), "
              f"solve_fast {dt3:7.3f} s; answers {got} {got3}", flush=True)
    for k in (2, 3):
        for m in (1000, 2000, 4000, 8000):
            cols = gen(rng, 10, m, k, "one")
            inst = C.to_inst(10, cols)
            t = time.perf_counter(); got, w = C.proj.solve(inst, k); dt = time.perf_counter() - t
            ok = (not got) or (C.structure_ok(10, cols, k, w) and C.s5.statement5(10, C.apply(cols, w), k - 1))
            print(f"base 10 k={k} one-blank m={m:6d}: restoration.solve {dt:7.3f} s ({1e6*dt/m:7.1f} us/column), answer {got}, filling ok {ok}", flush=True)
