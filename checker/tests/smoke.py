"""Quick self-check of the toolkit: the headline numbers, in under a minute.

Run from the project folder:   python3 -m checker.tests.smoke
Every line should end in PASS. (The whole-board lines need `pip install python-sat`.)
"""

import sys

from ..hamilton import count_hamiltonian_cycles
from ..hampath import count_ham_paths
from ..metacell import all_source_graphs
from ..waterwalk import WaterWalk, count_solutions, is_solution
from ..waterwalk_gadget import build_instance
from ..waterwalk_local import local_pictures

failures = 0


def check(label, got, expected):
    global failures
    ok = got == expected
    failures += not ok
    print(f'{label}: got {got}, expected {expected}  ' + ('PASS' if ok else 'FAIL'))


# 1. The example puzzle of arXiv:2510.21938 (Figure 7) and the solution printed there.
ground = {(1, 0), (2, 0), (3, 0), (3, 1), (3, 2), (4, 2), (1, 2), (1, 3), (2, 3), (3, 3)}
figure7 = WaterWalk(5, 5, frozenset({(r, c) for r in range(5) for c in range(5)} - ground),
                    {(3, 3): 3, (3, 0): 2, (2, 3): 1})
walk = [(4, 0), (4, 1), (4, 2), (3, 2), (3, 3), (3, 4), (2, 4), (2, 3), (2, 2), (1, 2), (1, 1), (2, 1), (2, 0), (3, 0)]
loop = frozenset((min(a, b), max(a, b)) for a, b in zip(walk, walk[1:] + walk[:1]))
check('paper example: printed solution accepted', is_solution(figure7, loop), True)
check('paper example: number of solutions found by the reference solver >= 1',
      count_solutions(figure7) >= 1, True)

# 2. Every way through one tile.
check('published 5x5 tile: local pictures', len(local_pictures(1, 'W')), 7)
check('7x7 tile (arm 2): local pictures', len(local_pictures(2, 'W')), 11)
check('proposed 9x9 tile (arm 3): local pictures', len(local_pictures(3, 'W')), 3)

# 3. Whole boards: solutions against Hamiltonian cycles.
try:
    from ..waterwalk import count_solutions_fast
    for rows, cols in ((2, 2), (2, 3), (2, 4)):
        verts = [(i, j) for i in range(rows) for j in range(cols)]
        graphs = list(all_source_graphs(rows, cols))
        cycles = [count_hamiltonian_cycles(verts, g) for g in graphs]
        sols3 = [count_solutions_fast(build_instance(rows, cols, g, 3)[0]) for g in graphs]
        check(f'{rows}x{cols} source graphs, 9x9 tile: solutions per graph', sols3, cycles)
    g = next(all_source_graphs(2, 2))
    check('2x2 source graph, published tile: solutions (1 Hamiltonian cycle)',
          count_solutions_fast(build_instance(2, 2, g, 1)[0]), 16)
except ImportError:
    print('whole-board checks skipped: python-sat is not installed')

# 4. Hamiltonian path counter on shapes with known answers.
strip = {(r, c) for r in range(2) for c in range(5)}
check('2x5 strip, corner to opposite end: Hamiltonian paths', count_ham_paths(strip, (0, 0), (1, 4)), 1)
square = {(r, c) for r in range(3) for c in range(3)}
check('3x3 square, corner to opposite corner: Hamiltonian paths', count_ham_paths(square, (0, 0), (2, 2)), 2)

print()
print('ALL PASS' if not failures else f'{failures} FAILED')
sys.exit(1 if failures else 0)
