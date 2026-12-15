"""Game-level (rules only) brute force on ONE sharing-2 gadget attached to a small 'stub'.

Purpose: the "only if" half of the sharing-2 theorem says that a gadget cannot have an odd
number of active ports unless the walk starts or ends inside it.  Whole instances J(G) for
non-Hamiltonian G are too large for exhaustive search over game states, so this experiment
tests exactly that statement on a 19- or 20-tile instance.

The stub is a pair of tiles S1, S2 that share a private feature s and the external links
x_k of the chosen ports (x_k is on P_k, Q_k, S1, S2).  Two one-feature tiles E1 = {e1},
E2 = {e2} (e1 also on S1, e2 also on S2) are added: a tile with a single feature takes part
in exactly one move, so E1 and E2 MUST be the two ends of the walk.  Optionally a tile
SC = {c, d} (c also on S1, d also on S2) is added, which flips the parity the stub asks for:

    S1, S2 have  2 + (active links) partners   without SC  ->  the stub wants an EVEN number
    S1, S2 have  3 + (active links) partners   with SC     ->  the stub wants an ODD number

The gadget allows only an EVEN number of active ports (Lemma 2 of tiles_sharing2.md), and
zero active ports would leave it disconnected from the stub.
Prediction:   solvable  <=>  SC is absent and at least 2 ports are attached.

Solver: tiles/bruteforce.cpp (search over game states).  Prune level 2 uses only reachability
and dead-end tiles; level 3 adds the local parity rule described in that file.

usage: python3 tiles/experiments/share2_gadget_stub.py [seconds_per_run=600]
"""
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
from tiles.game import Instance, simulate
from tiles.cbrute import solve_c
from tiles.static_sat import static_feasible
from tiles.reduction_share2 import build

LIMIT = float(sys.argv[1]) if len(sys.argv) > 1 else 600
base, index = build(1, [])
names = sorted(index, key=index.get)
bad = undecided = 0
for ports in [(1,), (2,), (3,), (1, 2), (1, 3), (2, 3), (1, 2, 3)]:
    for with_sc in (False, True):
        tiles = {t: set(base.tiles[index[t]]) for t in names}
        s1, s2 = {"s", "e1"}, {"s", "e2"}
        for k in ports:
            for t in (("P", 0, k), ("Q", 0, k)):
                tiles[t].add(("x", k))
            s1.add(("x", k)); s2.add(("x", k))
        extra = [s1, s2, {"e1"}, {"e2"}]
        if with_sc:
            s1.add("c"); s2.add("d")
            extra.append({"c", "d"})
        inst = Instance([tiles[t] for t in names] + extra)
        expect = (not with_sc) and len(ports) >= 2
        res = {}
        for lvl in (2, 3):
            ans, walk, info = solve_c(inst, LIMIT, 24, lvl)
            if ans is True:
                ok, msg = simulate(inst, walk)
                assert ok, msg
            res[lvl] = (ans, info)
            if ans is not None and lvl == 2:
                break
        feas = static_feasible(inst) is not None
        answers = {lvl: a for lvl, (a, _) in res.items()}
        decided = [a for a in answers.values() if a is not None]
        good = all(a == expect for a in decided) and feas == expect
        bad += (not good)
        undecided += (answers.get(2) is None)
        print(f"ports={ports!s:9s} SC={with_sc!s:5s} tiles={inst.n} share={inst.sharing_number()} predicted={expect!s:5s} "
              f"structural={feas!s:5s} | rules-only search (level 2): {answers.get(2)!s:5s} [{res[2][1]}]"
              + (f" | with parity rule (level 3): {answers[3]!s:5s} [{res[3][1]}]" if 3 in res else "")
              + f" | {'OK' if good else 'MISMATCH'}", flush=True)
print(f"\ncases contradicting the prediction: {bad}   cases the level-2 search could not decide within {LIMIT:.0f}s: {undecided}")
