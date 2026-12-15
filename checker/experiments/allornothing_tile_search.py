"""Search for an All or Nothing tile whose white region has exactly ONE Hamiltonian path
between every pair of its three ports.

Setting (same paradigm as the published tile of arXiv:2510.21938): a k x k tile contains one
"white region" W that the loop must cover completely in a single pass, entering at one port
and leaving at another. Everything else in the tile is wall (never visited).
Uniqueness of the local solution for a pair of ports means: W has exactly one Hamiltonian
path between the two port cells.

Shape of the tiles searched. k is odd, m = (k-1)/2. Base orientation: closed side = bottom.
Each open side has a port cell p in the middle of that side and a companion cell q next to
it on the outer ring, plus the two cells just inside them (a 2 x 2 block). These blocks are
forced: a port that is not used still has to be covered, so it must have two neighbours in
W. The companion is always on the same rotational side of the port, so that two tiles placed
side by side (rotated copies, never mirrored) have exactly one pair of adjacent white cells:
the two ports. W touches the outer ring nowhere else. The remaining cells of W are chosen
freely among the interior cells, and this program tries every choice.

Run from the project folder:   python3 -m checker.experiments.allornothing_tile_search 7
"""

import sys
import time
from itertools import combinations

from ..hampath import count_ham_paths


def fixed_cells(k):
    m = (k - 1) // 2
    ports = {'top': (0, m), 'right': (m, k - 1), 'left': (m, 0)}
    blocks = {
        'top': [(0, m), (0, m - 1), (1, m), (1, m - 1)],
        'right': [(m, k - 1), (m - 1, k - 1), (m, k - 2), (m - 1, k - 2)],
        'left': [(m, 0), (m + 1, 0), (m, 1), (m + 1, 1)],
    }
    fixed = {cell for block in blocks.values() for cell in block}
    return ports, fixed


def connected(cells):
    cells = set(cells)
    start = next(iter(cells))
    seen, stack = {start}, [start]
    while stack:
        r, c = stack.pop()
        for nb in ((r - 1, c), (r, c + 1), (r + 1, c), (r, c - 1)):
            if nb in cells and nb not in seen:
                seen.add(nb)
                stack.append(nb)
    return len(seen) == len(cells)


def quick_reject(W, ports):
    """Cheap necessary conditions for three Hamiltonian paths between the ports."""
    if len(W) % 2 == 0:
        return True
    colour = lambda cell: (cell[0] + cell[1]) % 2
    dark = sum(1 for cell in W if colour(cell) == 0)
    majority = 0 if dark * 2 > len(W) else 1
    if abs(2 * dark - len(W)) != 1:
        return True
    if any(colour(p) != majority for p in ports.values()):
        return True
    for (r, c) in W:                       # a cell with one neighbour can only be a path end
        deg = sum(1 for nb in ((r - 1, c), (r, c + 1), (r + 1, c), (r, c - 1)) if nb in W)
        if deg < 2:
            return True
    return not connected(W)


def render(W, k, ports):
    out = []
    for r in range(k):
        out.append(' '.join('P' if (r, c) in ports.values() else '.' if (r, c) in W else '#' for c in range(k)))
    return '\n'.join(out)


def search(k, out=sys.stdout):
    ports, fixed = fixed_cells(k)
    interior = [(r, c) for r in range(1, k - 1) for c in range(1, k - 1)]
    free = [cell for cell in interior if cell not in fixed]
    n = len(free)
    print(f'tile {k}x{k}: {len(fixed)} forced white cells, {n} free interior cells, {2 ** n} candidate shapes', file=out)
    t0 = time.time()
    examined = passed_quick = 0
    found = []
    pairs = (('left', 'top'), ('top', 'right'), ('left', 'right'))
    for mask in range(1 << n):
        examined += 1
        W = set(fixed)
        for i in range(n):
            if mask >> i & 1:
                W.add(free[i])
        if quick_reject(W, ports):
            continue
        passed_quick += 1
        counts = []
        for a, b in pairs:
            cnt = count_ham_paths(W, ports[a], ports[b], stop_after=2)
            counts.append(cnt)
            if cnt != 1:
                break
        if counts == [1, 1, 1]:
            found.append(frozenset(W))
            print(f'\nFOUND shape #{len(found)} ({len(W)} white cells) after {examined} candidates:', file=out)
            print(render(W, k, ports), file=out)
            out.flush()
    print(f'\nexamined {examined} shapes, {passed_quick} passed the quick tests, '
          f'{len(found)} have exactly one Hamiltonian path for each of the three port pairs '
          f'[{time.time() - t0:.0f}s]', file=out)
    return found


if __name__ == '__main__':
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    search(k)
