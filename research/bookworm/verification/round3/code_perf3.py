"""Round 3 / code lens, check 4 (second attempt): performance after change (1).

(a) restoration.solve at level 1, base 2, every cell a level-1 blank, 5,000 to 80,000 columns
    (same instances as code_perf2.py part (a), which measured the OLD code).
(b) solve_fast, base 10^18, k = 3, variants "one" and "dense" of code_perf.py, 4,000 to 64,000
    columns, with the garbage collector on and off (is the slow rise of the time per column in
    code_perf.log the collector?).
(c) memory: profile cache of fast.py for bases 10^18 and 2^2000+1 (k = 3 and 4, dense, 16,000
    columns), back-pointer list, apply memo.
(d) size of the sets R_i and time per column on dense huge-base instances as the number of
    columns grows (levels 3, 4, 5).

usage: python3 code_perf3.py [a] [b] [c] [d]
"""
import sys, time, random, tracemalloc, gc
import code_common as C
from code_perf import gen

parts = sys.argv[1:] or ["a", "b", "c", "d"]

if "a" in parts:
    print("(a) restoration.solve, level 1, base 2, every cell a level-1 blank", flush=True)
    prev = None
    for m in (5000, 10000, 20000, 40000, 80000):
        cols = [(-1, -1, -1)] * m + [(0, 0, -1)]
        inst = C.to_inst(2, cols)
        best = None
        for _ in range(3):
            t = time.perf_counter(); got, w = C.proj.solve(inst, 1); dt = time.perf_counter() - t
            best = dt if best is None else min(best, dt)
        ok = got and C.check_filling(2, cols, 1, w, None)
        t = time.perf_counter(); got3, w3 = C.projfast.solve_fast(inst, 1); dt3 = time.perf_counter() - t
        ok3 = got3 and C.check_filling(2, cols, 1, w3, None)
        ratio = "" if prev is None else f"  ratio to previous size {best/prev:.2f}"
        prev = best
        print(f"  m={m:6d}: restoration.solve {best:7.3f} s = {1e6*best/m:7.1f} us/column (filling valid {ok});  "
              f"solve_fast {dt3:6.3f} s = {1e6*dt3/m:5.1f} us/column (filling valid {ok3}){ratio}", flush=True)
    # a no-instance and an instance with no blank, long
    m = 40000
    cols = [(1, 1, 0)] * m + [(0, 0, 0)]                      # base 2: 1+1 = 0 carry 1 ... top 0 -> invalid
    inst = C.to_inst(2, cols)
    t = time.perf_counter(); r = C.proj.solve(inst, 1); dt = time.perf_counter() - t
    print(f"  m={m}: no blank, invalid: restoration.solve -> {r}  {dt:.3f} s; solve_fast -> {C.projfast.solve_fast(inst, 1)}")
    cols = [(1, 1, 0)] + [(1, 1, 1)] * (m - 1) + [(0, 0, 1)]   # valid, no blank
    inst = C.to_inst(2, cols)
    t = time.perf_counter(); r = C.proj.solve(inst, 1); dt = time.perf_counter() - t
    print(f"  m={m}: no blank, valid:   restoration.solve -> {r}  {dt:.3f} s; solve_fast -> {C.projfast.solve_fast(inst, 1)}")
    # base 10 dense level 1 as in code_perf.py (old code: 578 to 620 us/column)
    rng = random.Random(77)
    for m in (2000, 4000, 8000, 16000):
        cols = gen(rng, 10, m, 1, "dense")
        inst = C.to_inst(10, cols)
        t = time.perf_counter(); got, w = C.proj.solve(inst, 1); dt = time.perf_counter() - t
        ok = (not got) or C.check_filling(10, cols, 1, w, None)
        print(f"  base 10 k=1 dense m={m:6d}: restoration.solve {dt:7.3f} s = {1e6*dt/m:6.1f} us/column, answer {got}, filling valid {ok}", flush=True)

if "b" in parts:
    print("(b) solve_fast, base 10^18, k = 3; best of 3; garbage collector on / off", flush=True)
    for variant in ("one", "dense"):
        for gc_on in (True, False):
            rng = random.Random(77)
            row = []
            for m in (4000, 8000, 16000, 32000, 64000):
                cols = gen(rng, 10 ** 18, m, 3, variant)
                inst = C.to_inst(10 ** 18, cols)
                best = None
                for _ in range(3):
                    gc.collect()
                    if not gc_on:
                        gc.disable()
                    t = time.perf_counter(); got, w = C.projfast.solve_fast(inst, 3); dt = time.perf_counter() - t
                    gc.enable()
                    best = dt if best is None else min(best, dt)
                    del w
                row.append(1e6 * best / m)
            print(f"  {variant:5s} gc {'on ' if gc_on else 'off'}: us/column for m = 4000 .. 64000: "
                  + ", ".join(f"{x:.1f}" for x in row), flush=True)

if "c" in parts:
    print("(c) memory (tracemalloc), dense, 16,000 columns", flush=True)
    for name, n in (("10^18", 10 ** 18), ("2^2000+1", 2 ** 2000 + 1)):
        for k in (3, 4):
            rng = random.Random(5)
            cols = gen(rng, n, 16000, k, "dense")
            inst = C.to_inst(n, cols)
            tracemalloc.start()
            f = C.projfast.Fast(inst, k)
            for col in f.cols:
                f.profile(col)
            cur, peak = tracemalloc.get_traced_memory()
            tracemalloc.stop()
            patterns = {tuple(c if c[0] == "b" else "d" for c in col) for col in f.cols}
            tracemalloc.start()
            st = {}
            got, w = C.projfast.solve_fast(inst, k, st)
            cur2, peak2 = tracemalloc.get_traced_memory()
            tracemalloc.stop()
            print(f"  base {name:8s} k={k}: profile cache {cur/1e6:7.1f} MB for {len(f.profile_cache)} cached columns "
                  f"({len(patterns)} distinct blank patterns, max pieces {f.max_pieces}); whole solve_fast peak {peak2/1e6:7.1f} MB "
                  f"(widest R_i {st['widest_reachable_set']})", flush=True)

if "d" in parts:
    print("(d) dense huge-base instances (base 10^18): largest R_i and time, by level and number of columns", flush=True)
    rng = random.Random(11)
    for k in (3, 4, 5):
        for m in (12, 25, 50, 100, 200):
            widest = 0
            tmax = 0.0
            ttot = 0.0
            memo = 0
            cnt = 0
            t_start = time.perf_counter()
            while cnt < 40 and time.perf_counter() - t_start < 20:
                cols = C.rand_instance(rng, 10 ** 18, m, k, rng.choice([0.15, 0.3, 0.5]), planted=rng.random() < 0.5,
                                       edge=rng.random() < 0.6)
                inst = C.to_inst(10 ** 18, cols)
                st = {}
                t = time.perf_counter()
                f_answer = C.projfast.solve_fast(inst, k, st)[0]
                dt = time.perf_counter() - t
                cnt += 1
                ttot += dt
                tmax = max(tmax, dt)
                widest = max(widest, st["widest_reachable_set"])
            print(f"  level {k}, {m:4d} columns: {cnt:3d} instances, largest R_i {widest:6d}, mean {1e3*ttot/cnt:9.2f} ms, "
                  f"max {1e3*tmax:9.2f} ms, mean per column {1e6*ttot/cnt/m:9.1f} us", flush=True)
