"""Search for a "sealed" All or Nothing tile.

Idea. In All or Nothing the loop covers a visited region with one Hamiltonian path, and it
can leave the region only from the two END cells of that path. So if the white region W of
a tile satisfies

  (S1) every Hamiltonian path of W whose two ends lie on the boundary of W joins two of the
       three ports, and for each pair of ports there is exactly one such path;
  (S2) each port's neighbours inside the tile all belong to W, so the only way out of a port
       is straight across the tile border;
  (S3) the middle border cell of the closed side belongs to W (it is not a port), so a
       neighbour's unused port never faces a wall cell;

then the walls can never be entered (no port touches a wall), neighbouring tiles can only be
joined port to port, and each tile has exactly one local solution per pair of ports.
A boundary cell of W is a cell of W on the outer ring of the tile or next to a non-W cell.

Family searched. k odd, m = (k-1)/2, closed side = bottom. On each open side the three ring
cells m-1, m, m+1 and the three cells just inside them are white. On the closed side the ring
cells m and m-1 (variant "2") or m-1, m, m+1 (variant "3") are white together with the cells
needed to avoid dead ends. All other ring cells are wall. Every choice of the remaining
interior cells is tried.

Run from the project folder:   python3 -m checker.experiments.allornothing_sealed_search 7
"""

import sys
import time
from itertools import combinations

from ..hampath import count_ham_paths
from .allornothing_tile_search import connected


def family(k, variant):
    m = (k - 1) // 2
    ports = {'top': (0, m), 'right': (m, k - 1), 'left': (m, 0)}
    fixed = set()
    for d in (-1, 0, 1):
        fixed |= {(0, m + d), (1, m + d)}              # top exit
        fixed |= {(m + d, k - 1), (m + d, k - 2)}      # right exit
        fixed |= {(m + d, 0), (m + d, 1)}              # left exit
    if variant == '2':
        fixed |= {(k - 1, m), (k - 1, m - 1), (k - 2, m), (k - 2, m - 1)}
    else:
        fixed |= {(k - 1, m - 1), (k - 1, m), (k - 1, m + 1), (k - 2, m - 1), (k - 2, m + 1)}
    return ports, fixed


def boundary_cells(W, k):
    out = set()
    for (r, c) in W:
        if r in (0, k - 1) or c in (0, k - 1):
            out.add((r, c))
        elif any(nb not in W for nb in ((r - 1, c), (r, c + 1), (r + 1, c), (r, c - 1))):
            out.add((r, c))
    return out


def quick_reject(W, ports):
    if len(W) % 2 == 0:
        return True
    dark = sum(1 for (r, c) in W if (r + c) % 2 == 0)
    if abs(2 * dark - len(W)) != 1:
        return True
    majority = 0 if dark * 2 > len(W) else 1
    if any((p[0] + p[1]) % 2 != majority for p in ports.values()):
        return True
    for (r, c) in W:
        if sum(1 for nb in ((r - 1, c), (r, c + 1), (r + 1, c), (r, c - 1)) if nb in W) < 2:
            return True
    return not connected(W)


def is_sealed(W, k, ports):
    """Conditions S1-S3 (S2 and S3 hold by construction of the family)."""
    port_cells = set(ports.values())
    for a, b in combinations(sorted(port_cells), 2):
        if count_ham_paths(W, a, b, stop_after=2) != 1:
            return False
    for a, b in combinations(sorted(boundary_cells(W, k)), 2):
        if a in port_cells and b in port_cells:
            continue
        if count_ham_paths(W, a, b, stop_after=1):
            return False
    return True


def render(W, k, ports):
    return '\n'.join(' '.join('P' if (r, c) in ports.values() else '.' if (r, c) in W else '#'
                              for c in range(k)) for r in range(k))


def search(k, variant, out=sys.stdout):
    ports, fixed = family(k, variant)
    free = [(r, c) for r in range(1, k - 1) for c in range(1, k - 1) if (r, c) not in fixed]
    n = len(free)
    print(f'tile {k}x{k}, closed-side variant {variant}: {len(fixed)} forced white cells, '
          f'{n} free interior cells, {2 ** n} candidate shapes', file=out)
    t0 = time.time()
    quick = unique3 = 0
    found = []
    port_pairs = list(combinations(sorted(ports.values()), 2))
    for mask in range(1 << n):
        W = set(fixed)
        for i in range(n):
            if mask >> i & 1:
                W.add(free[i])
        if quick_reject(W, ports):
            continue
        quick += 1
        if any(count_ham_paths(W, a, b, stop_after=2) != 1 for a, b in port_pairs):
            continue
        unique3 += 1
        if is_sealed(W, k, ports):
            found.append(frozenset(W))
            print(f'\nSEALED shape #{len(found)} ({len(W)} white cells):', file=out)
            print(render(W, k, ports), file=out)
            out.flush()
    print(f'{2 ** n} shapes, {quick} passed the quick tests, {unique3} have one path per port pair, '
          f'{len(found)} are sealed  [{time.time() - t0:.0f}s]\n', file=out)
    return found


if __name__ == '__main__':
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    for variant in ('2', '3'):
        search(k, variant)
