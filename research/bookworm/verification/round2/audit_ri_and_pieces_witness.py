"""Finds, among the instances of fast_crosscheck.py 10000 3 (Parts 2 and 3) and crosscheck.py,
concrete instances with (a) more than 21 pieces in one column, (b) a set R_i larger than 19,
and confirms (b) with the statistics of restoration.solve (the Section 4 algorithm) itself.
usage: python3 -B research/bookworm/verification/round2/audit_ri_and_pieces_witness.py
"""
import os, sys, random
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "audit_replay_generators.py")).read().split("def summarise")[0]
exec(src)          # imports, gen_crosscheck, gen_fast
from bookworm.restoration import solve

rng = random.Random(3); N = 10000
part2, part3 = {}, {}
for k in (1, 2, 3, 4):
    target = N if k < 4 else N // 4
    L = []
    while len(L) < target:
        inst = gen_fast(rng, k, [2, 2, 3, 3, 4, 5, 10], 4, planted=(len(L) % 2 == 0))
        if inst[0] ** len(blanks(inst)) > 60000:
            continue
        L.append(inst)
    part2[k] = L
for k in (1, 2, 3, 4):
    target = min(N // 2, 1500) if k < 4 else min(N // 8, 400)
    L = []
    while len(L) < target:
        L.append(gen_fast(rng, k, list(range(11, 61)), 6, planted=(len(L) % 2 == 0)))
    part3[k] = L

def scan(name, parts):
    best_p = (0, None); best_w = (0, None); over19 = 0; over21 = 0; tot = 0
    for k, L in parts.items():
        for idx, inst in enumerate(L):
            st = {}
            solve_fast(inst, k, st)
            tot += 1
            over19 += st["widest_reachable_set"] > 19
            over21 += st["max_pieces"] > 21
            if st["max_pieces"] > best_p[0]: best_p = (st["max_pieces"], (k, idx, inst))
            if st["widest_reachable_set"] > best_w[0]: best_w = (st["widest_reachable_set"], (k, idx, inst))
    print(f"{name}: {tot} instances; with more than 21 pieces in some column: {over21}; with some R_i larger than 19: {over19}")
    print("  most pieces:", best_p)
    k, idx, inst = best_w[1]
    st = {}
    solve(inst, k, st)
    print(f"  largest R_i by solve_fast: {best_w[0]}; restoration.solve reports for the same instance: {st['widest_reachable_set']}")
    print("  instance:", (k, idx, inst))

scan("fast_crosscheck Part 2", part2)
scan("fast_crosscheck Part 3", part3)
for seed, planted, name in ((1, False, "crosscheck.py 20000 1"), (7, True, "crosscheck.py 20000 7 planted")):
    rng = random.Random(seed); N = 20000; out = {}
    for k in (1, 2, 3, 4):
        target = N if k < 4 else N // 4
        L = []
        while len(L) < target:
            inst = gen_crosscheck(rng, k, planted)
            if inst[0] ** len(blanks(inst)) > 60000:
                continue
            L.append(inst)
        out[k] = L
    scan(name, out)
