"""Search for an All or Nothing tile in the "diamond" family.

Why diamonds. Colour the cells like a chessboard. A region with an odd number of cells and
one more cell of colour Y than of colour X can only be covered by a Hamiltonian path whose
two END cells both have colour Y. The loop can leave a region only from the end cells of the
path that covers it. So if every Y-coloured cell on the outer boundary of the white region W
is a port, the loop can leave W only through ports, whatever lies next to W. A diamond
(all cells within a fixed number of steps of the centre) has a rim of a single colour, which
is exactly what is needed: make the rim X and the ports Y.

The family. k odd, m = (k-1)/2, centre (m, m). W0 = all cells of the k x k tile within m+1
steps of the centre. Its rim cells (exactly m+1 steps away) have colour X. On each side of
the tile W0 has three border cells: the middle one (colour Y) and its two neighbours (X).
Ports: the middle border cells of the top, left and right sides. The middle border cell of
the bottom side, c, is white but is not a port. To balance the colours, some X cells strictly
inside W0 are removed; each becomes a one-cell region completely surrounded by W (a "hole",
as in the published tile). Two holes are never side by side because they have the same colour.
The program tries every possible set of holes and keeps the tiles where
  * each pair of ports is joined by exactly one Hamiltonian path of W, and
  * no Hamiltonian path of W ends at c.

Run from the project folder:   python3 -m checker.experiments.allornothing_diamond_search 7 9
"""

import sys
import time
from itertools import combinations

from ..hampath import count_ham_paths
from .allornothing_tile_search import connected


def diamond(k):
    m = (k - 1) // 2
    dist = lambda cell: abs(cell[0] - m) + abs(cell[1] - m)
    W0 = {(r, c) for r in range(k) for c in range(k) if dist((r, c)) <= m + 1}
    ports = {'top': (0, m), 'left': (m, 0), 'right': (m, k - 1)}
    c = (k - 1, m)
    y_parity = m % 2                                  # ports are m steps from the centre
    X = {cell for cell in W0 if dist(cell) % 2 != y_parity}
    Y = W0 - X
    inner_X = sorted(cell for cell in X if dist(cell) < m + 1)
    return m, W0, ports, c, X, Y, inner_X


def render(W, k, ports, c):
    def ch(cell):
        if cell in ports.values():
            return 'P'
        if cell == c:
            return 'c'
        return '.' if cell in W else '#'
    return '\n'.join(' '.join(ch((r, col)) for col in range(k)) for r in range(k))


def search(k, out=sys.stdout, limit=None):
    m, W0, ports, c, X, Y, inner_X = diamond(k)
    n_holes = len(X) - (len(Y) - 1)
    total = 1
    for i in range(n_holes):
        total = total * (len(inner_X) - i) // (i + 1)
    print(f'tile {k}x{k}: diamond has {len(W0)} cells ({len(Y)} of port colour, {len(X)} of rim colour); '
          f'{n_holes} holes to choose among {len(inner_X)} inner rim-colour cells: {total} candidates', file=out)
    t0 = time.time()
    port_pairs = list(combinations(sorted(ports.values()), 2))
    tried = structurally_ok = found = 0
    results = []
    for holes in combinations(inner_X, n_holes):
        tried += 1
        if limit and tried > limit:
            break
        W = W0 - set(holes)
        if any(sum(1 for nb in ((r - 1, cc), (r, cc + 1), (r + 1, cc), (r, cc - 1)) if nb in W) < 2
               for (r, cc) in W):
            continue
        if not connected(W):
            continue
        structurally_ok += 1
        if any(count_ham_paths(W, a, b, stop_after=2) != 1 for a, b in port_pairs):
            continue
        if any(count_ham_paths(W, p, c, stop_after=1) for p in ports.values()):
            continue
        found += 1
        results.append((frozenset(W), holes))
        print(f'\nFOUND tile #{found} ({len(W)} white cells, holes at {list(holes)}):', file=out)
        print(render(W, k, ports, c), file=out)
        out.flush()
    print(f'{tried} hole sets tried, {structurally_ok} connected without dead ends, {found} tiles found '
          f'[{time.time() - t0:.0f}s]\n', file=out)
    out.flush()
    return results


if __name__ == '__main__':
    sizes = [int(x) for x in sys.argv[1:]] or [7, 9]
    for k in sizes:
        search(k)
