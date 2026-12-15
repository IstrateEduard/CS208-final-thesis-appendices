"""Round 3 / code lens, addition to check 3: levels 6 and 7 (the note says levels above 5 were
not run).  Part 1: bases 2..5, at most 30,000 fillings, against my own evaluation of the
definition (my_brute), fillings checked by my_statement, restoration.solve as well.
Part 2: huge bases, dense, up to 8 columns, against section5_impl (answers, fillings by
statement5, exactly_one_fast against statement5)."""
import random, time
import code_common as C

t0 = time.time()
rng = random.Random(606)
for k in (6, 7):
    res = dict(n=0, yes=0, bad=0, bad_fill=0, bad_slow=0, bad_unique=0, widest=0, pieces=0)
    while res["n"] < 4000:
        n = rng.choice([2, 2, 3, 3, 4, 5])
        cols = C.rand_instance(rng, n, rng.randint(1, 4), k, rng.choice([0.2, 0.4, 0.6]), planted=rng.random() < 0.5)
        if C.n_fillings(n, cols) > 30000:
            continue
        truth = C.my_brute(n, cols, k)
        inst = C.to_inst(n, cols)
        st = {}
        got, w = C.projfast.solve_fast(inst, k, st)
        res["n"] += 1; res["yes"] += truth
        res["widest"] = max(res["widest"], st["widest_reachable_set"]); res["pieces"] = max(res["pieces"], st["max_pieces"])
        if got != truth or (not got and w is not None):
            res["bad"] += 1; print("ANSWER", n, cols, k, got, truth)
        if got and not C.check_filling(n, cols, k, w, C.oracle_brute):
            res["bad_fill"] += 1; print("FILLING", n, cols, k, w)
        got2, w2 = C.proj.solve(inst, k)
        if got2 != truth or (got2 and not C.check_filling(n, cols, k, w2, C.oracle_brute)):
            res["bad_slow"] += 1; print("restoration.solve", n, cols, k, got2, w2)
        if C.projfast.exactly_one_fast(inst, k) != C.my_statement(n, cols, k):
            res["bad_unique"] += 1; print("exactly_one_fast", n, cols, k)
    print(f"Part 1, level {k}: {res}", flush=True)
for k in (6, 7):
    res = dict(n=0, yes=0, bad=0, bad_fill=0, bad_unique=0, widest=0, pieces=0)
    while res["n"] < 3000:
        n = rng.choice([10 ** 6, 10 ** 18, rng.getrandbits(60) | (1 << 59), 2 ** 1024 + rng.randrange(1000), 2 ** 2000 + rng.randrange(1000)])
        cols = C.rand_instance(rng, n, rng.randint(1, 8), k, rng.choice([0.15, 0.3, 0.5, 0.65]), planted=rng.random() < 0.5,
                               edge=rng.random() < 0.6)
        theirs = C.s5.solve5(n, cols, k)
        inst = C.to_inst(n, cols)
        st = {}
        got, w = C.projfast.solve_fast(inst, k, st)
        res["n"] += 1; res["yes"] += theirs
        res["widest"] = max(res["widest"], st["widest_reachable_set"]); res["pieces"] = max(res["pieces"], st["max_pieces"])
        if got != theirs or (not got and w is not None):
            res["bad"] += 1; print("ANSWER", n, cols, k, got, theirs)
        elif got and not C.check_filling(n, cols, k, w, C.oracle_s5):
            res["bad_fill"] += 1; print("FILLING", n, cols, k, w)
        if C.projfast.exactly_one_fast(inst, k) != C.s5.statement5(n, cols, k):
            res["bad_unique"] += 1; print("exactly_one_fast", n, cols, k)
    print(f"Part 2, level {k}: {res}", flush=True)
print(f"time {time.time()-t0:.0f}s")
