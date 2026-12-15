"""Smoke tests: hand-checkable instances for the rules engine and both solvers."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
from tiles.game import Instance, simulate, solve, solve_plain
from tiles.satsolver import solve_sat
from tiles.reduction import build_instance, solution_from_cycle, hamiltonian_cycle

def check(inst, expect, label):
    r1, r2, r3 = solve(inst), solve_plain(inst), solve_sat(inst)
    got = [r is not None for r in (r1, r2, r3)]
    for r in (r1, r2, r3):
        if r is not None:
            ok, msg = simulate(inst, r)
            assert ok, (label, msg, r)
    assert got == [expect] * 3, (label, got, expect)
    print(f"ok  {label}: solvable={expect}")

# two tiles sharing two features: one move clears both
check(Instance([{"f", "g"}, {"f", "g"}]), True, "two twins")
# the claw with doubled edges: structure graph is Eulerian but the puzzle is stuck
check(Instance([{"a1","a2","b1","b2","c1","c2"}, {"a1","a2"}, {"b1","b2"}, {"c1","c2"}]), False, "doubled claw")
# one feature on four tiles: first move empties two tiles, the walk is stuck
check(Instance([{"f"}] * 4), False, "one feature on 4 tiles")
# sharing number 1, Euler trail exists: path of three tiles
check(Instance([{"x"}, {"x", "y"}, {"y"}]), True, "path")
# odd feature count: unsolvable even with teleports
check(Instance([{"x"}, {"x"}, {"x"}]), False, "odd feature")
# reduction on the triangle (Hamiltonian) and on the 3-vertex path (not Hamiltonian)
tri = build_instance(3, [(0,1),(1,2),(0,2)])
ok, msg = simulate(tri, solution_from_cycle([0,1,2])); assert ok, msg
check(tri, True, "reduction(triangle)")
check(build_instance(3, [(0,1),(1,2)]), False, "reduction(path P3)")
print("ALL PASS")
