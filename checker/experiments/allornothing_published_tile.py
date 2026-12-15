"""How non-unique is the published All or Nothing tile (arXiv:2510.21938, Figure 3)?

The tile is an 11 x 11 block. Its "big white region" must be covered completely by the loop
in one pass, entering through one exit and leaving through another. Every Hamiltonian path
of the white region between two exit cells is therefore a different local solution.

The cell lists below were read off the TikZ drawing code of Figure 3
(references/paper_2510.21938_source/main.tex, lines 326-355). In the figure x runs to the
right and y runs upwards, both 0..10; here a cell is written (x, y) in the figure's own
coordinates.

Run from the project folder:   python3 -m checker.experiments.allornothing_published_tile
"""

import sys
import time

from ..hampath import count_ham_paths

# Shaded areas of Figure 3 (not part of the white region)
BOTTOM_PART = ({(0, y) for y in range(0, 4)} | {(1, 0), (2, 0)}
               | {(x, y) for x in (3, 4) for y in range(0, 4)}
               | {(x, y) for x in (5, 6) for y in range(0, 3)}
               | {(7, y) for y in range(0, 4)} | {(8, 0), (9, 0)}
               | {(10, y) for y in range(0, 5)})
TOP_LEFT_PART = {(0, y) for y in range(6, 11)} | {(1, 10), (2, 10), (3, 10)} | {(1, 7)}
TOP_RIGHT_PART = {(x, 10) for x in range(6, 11)} | {(10, 7), (10, 8), (10, 9)} | {(7, 9)}
ONE_CELL_REGION = {(5, 6)}

ALL = {(x, y) for x in range(11) for y in range(11)}
WHITE = ALL - BOTTOM_PART - TOP_LEFT_PART - TOP_RIGHT_PART - ONE_CELL_REGION

# White cells on the border of the tile: the three exits, each two cells wide.
EXITS = {'left': [(0, 4), (0, 5)], 'top': [(4, 10), (5, 10)], 'right': [(10, 5), (10, 6)]}


def picture():
    rows = []
    for y in range(10, -1, -1):
        row = ''
        for x in range(11):
            cell = (x, y)
            row += ('.' if cell in WHITE else 'o' if cell in ONE_CELL_REGION else '#') + ' '
        rows.append(row.rstrip())
    return '\n'.join(rows)


if __name__ == '__main__':
    cap = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
    print('Published All or Nothing tile (. white region, # foundational parts, o one-cell region):')
    print(picture())
    print(f'white region: {len(WHITE)} cells; border cells of the white region: '
          f'{sorted(c for c in WHITE if c[0] in (0, 10) or c[1] in (0, 10))}')
    print()
    print(f'Hamiltonian paths of the white region between exit cells (counting stops at {cap}):')
    for a, b in (('left', 'top'), ('top', 'right'), ('left', 'right')):
        for ca in EXITS[a]:
            for cb in EXITS[b]:
                t0 = time.time()
                n = count_ham_paths(WHITE, ca, cb, stop_after=cap)
                shown = f'at least {n}' if n >= cap else str(n)
                print(f'  {a} {ca} -> {b} {cb}: {shown}   [{time.time() - t0:.1f}s]')
                sys.stdout.flush()
