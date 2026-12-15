"""Round 3 / code lens, test A: EVERY instance of small families.

For each instance:
  truth   = my own evaluation of the definition (code_common.my_brute)
  second  = round-1 referee's bf_grouping (ref_impl.py)
  fast    = bookworm.fast.solve_fast            -> answer and filling
  slow    = bookworm.restoration.solve          -> answer and filling
  every returned filling (also at level 1) is checked with my own code (structure, then
  integer validity at level 1 or my_statement for S_{k-1}).
  exactly_one_fast(inst, k) is compared with my_statement(S_k) on the instance.

usage: python3 code_test_exhaustive.py base m k [stride]
"""
import sys, time
from multiprocessing import Pool
import code_common as C

base, m, k = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
stride = int(sys.argv[4]) if len(sys.argv) > 4 else 1
CELLS = list(range(base)) + [-j for j in range(1, k + 1)]
NC = len(CELLS)
TOTAL = NC ** (3 * m + 1)


def decode(idx):
    cells = []
    for _ in range(3 * m + 1):
        cells.append(CELLS[idx % NC])
        idx //= NC
    cols = [tuple(cells[3 * i:3 * i + 3]) for i in range(m)]
    cols.append((0, 0, cells[3 * m]))
    return cols


def work(rng_):
    lo, hi = rng_
    res = dict(n=0, yes=0, bad_fast=0, bad_slow=0, bad_second=0, fill_fast=0, bad_fill_fast=0,
               fill_slow=0, bad_fill_slow=0, bad_unique=0, examples=[])
    for idx in range(lo, hi, stride):
        cols = decode(idx)
        inst = C.to_inst(base, cols)
        sols = C.my_solutions(base, cols)
        truth = C.my_brute(base, cols, k)
        res["n"] += 1
        res["yes"] += truth
        if C.ref.bf_grouping(base, cols, k) != truth:
            res["bad_second"] += 1
            res["examples"].append(("second", cols))
        got, w = C.projfast.solve_fast(inst, k)
        if got != truth:
            res["bad_fast"] += 1
            res["examples"].append(("fast", cols, got, truth))
        if got:
            res["fill_fast"] += 1
            if not C.check_filling(base, cols, k, w, C.oracle_brute):
                res["bad_fill_fast"] += 1
                res["examples"].append(("fill_fast", cols, w))
        elif w is not None:
            res["bad_fill_fast"] += 1
            res["examples"].append(("fill_fast_nonnull_on_no", cols, w))
        got2, w2 = C.proj.solve(inst, k)
        if got2 != truth:
            res["bad_slow"] += 1
            res["examples"].append(("slow", cols, got2, truth))
        if got2:
            res["fill_slow"] += 1
            if not C.check_filling(base, cols, k, w2, C.oracle_brute):
                res["bad_fill_slow"] += 1
                res["examples"].append(("fill_slow", cols, w2))
        if C.projfast.exactly_one_fast(inst, k) != C.my_statement(base, cols, k, sols):
            res["bad_unique"] += 1
            res["examples"].append(("unique", cols))
    res["examples"] = res["examples"][:5]
    return res


if __name__ == "__main__":
    t0 = time.time()
    step = max(1, TOTAL // 400)
    chunks = [(a, min(TOTAL, a + step)) for a in range(0, TOTAL, step)]
    if stride > 1:
        chunks = [(a + (-a) % stride, b) for a, b in chunks]
    tot = None
    with Pool(4) as pool:          # round 3, second attempt: at most 4 workers
        for r in pool.imap_unordered(work, chunks):
            if tot is None:
                tot = r
            else:
                for key in r:
                    tot[key] = tot[key] + r[key]
    ex = tot.pop("examples")
    print(f"base {base}, {m} column(s), level {k}, stride {stride}: {tot}  time {time.time()-t0:.0f}s", flush=True)
    for e in ex[:10]:
        print("   EXAMPLE", e, flush=True)
