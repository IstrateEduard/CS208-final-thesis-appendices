"""Exhaustive analysis of ONE Water Walk tile: every way a solution can look inside it.

This is the computation the uniqueness proof rests on, so it is written to be easy to audit:
a plain search over every possibility, with no clever shortcuts and no SAT solver.

Setting. A board is tiled by k x k tiles (k = 2L+3) as in waterwalk_gadget.py. Fix one tile.
A "local picture" is the set of loop segments that touch at least one cell of the tile.
It consists of segments between two tile cells and "crossings": segments between a cell on
the tile's outer ring and the cell just outside the tile. Outside cells get coordinates
outside the range 0..k-1.

What we use about the rest of the board (and nothing else):
  (E1) every cell just outside the tile is water. True because the outer ring of every tile
       is water. (At the edge of the board there is no cell at all; allowing a crossing there
       only makes the list of pictures longer, never shorter.)
  (E2) the loop is not contained in a single tile. True when the board has at least 2 tiles,
       because the loop must pass through the clue of every tile.

Every solution, restricted to the tile, satisfies:
  (N1) every tile cell is touched by 0 or 2 segments of the picture;
  (N2) the picture contains no closed loop (by E2), so it is a set of paths whose two ends
       are crossings;
  (N3) the clue cell is touched by 2 segments;
  (N4) no water cell of the tile has two water cells as its two neighbours along the loop,
       where outside cells count as water (by E1). This is exactly "no 3 water cells in a row
       with the middle one inside the tile";
  (N5) the ground stretch through the clue cell has exactly 2L+1 cells. (Ground cells are not
       on the outer ring, so a ground stretch never leaves the tile.)

`local_pictures` lists every edge set satisfying N1-N5. The search decides the segments cell
by cell in reading order. When it reaches a cell, the segments to the cell above and to the
left are already decided, and it tries every choice for the remaining ones. A choice is
abandoned only for a reason that no later choice could repair:
  * N1, N3 or N4 fails at that cell (all of its segments are decided by then), or
  * the segments chosen so far already contain a closed loop through that cell (N2).
N5 is tested once all segments are decided.
"""

from .grid import edge
from .waterwalk_gadget import tile_cells, tile_size


def local_pictures(L, closed='W', counters=None):
    """Every local picture of the tile with arm length L and closed side `closed`.

    Returns a list of frozensets of edges. `counters`, if given, receives the number of
    search nodes visited and of leaves checked."""
    k = tile_size(L)
    ground, clue_cell, clue_value = tile_cells(L, closed)

    def is_water(cell):          # outside cells are water by (E1)
        return cell not in ground

    def inside(cell):
        return 0 <= cell[0] < k and 0 <= cell[1] < k

    cells = [(r, c) for r in range(k) for c in range(k)]
    chosen = set()               # the segments chosen so far
    pictures = []
    nodes = leaves = 0

    def chosen_nbrs(cell):
        r, c = cell
        return [nb for nb in ((r - 1, c), (r, c + 1), (r + 1, c), (r, c - 1)) if edge(cell, nb) in chosen]

    def cell_is_fine(cell):
        """N1 and N4 (and N3) at a cell all of whose segments are decided."""
        nbrs = chosen_nbrs(cell)
        if len(nbrs) not in (0, 2):
            return False
        if cell == clue_cell and len(nbrs) != 2:
            return False
        if len(nbrs) == 2 and is_water(cell) and is_water(nbrs[0]) and is_water(nbrs[1]):
            return False
        return True

    def options(cell):
        """Segments of `cell` not decided yet: to the right and below always; and the
        crossings to the outside above / to the left when the cell is on that ring side."""
        r, c = cell
        opts = [(r, c + 1), (r + 1, c)]
        if r == 0:
            opts.append((r - 1, c))
        if c == 0:
            opts.append((r, c - 1))
        return opts

    def search(index):
        nonlocal nodes, leaves
        nodes += 1
        if index == len(cells):
            leaves += 1
            if has_no_closed_loop() and clue_stretch_length() == clue_value:
                pictures.append(frozenset(chosen))
            return
        cell = cells[index]
        opts = options(cell)
        for mask in range(1 << len(opts)):
            picked = [edge(cell, opts[i]) for i in range(len(opts)) if mask >> i & 1]
            chosen.update(picked)
            if cell_is_fine(cell) and not closes_a_loop(cell):
                search(index + 1)
            chosen.difference_update(picked)

    def closes_a_loop(cell):
        """True if following the chosen segments from `cell` leads back to `cell`."""
        nbrs = chosen_nbrs(cell)
        if len(nbrs) != 2:
            return False
        prev, cur = cell, nbrs[0]
        while inside(cur) and cur != cell:
            onward = [nb for nb in chosen_nbrs(cur) if nb != prev]
            if not onward:
                return False        # the path stops at a cell whose segments are not decided yet
            prev, cur = cur, onward[0]
        return cur == cell

    def has_no_closed_loop():
        """N2: follow every path from each tile cell; a closed loop never reaches the outside."""
        seen = set()
        for start in cells:
            if start in seen or not chosen_nbrs(start):
                continue
            # walk in both directions from `start` until we leave the tile or come back
            component, reached_outside = {start}, False
            for first in chosen_nbrs(start):
                prev, cur = start, first
                while inside(cur) and cur != start:
                    component.add(cur)
                    a, b = chosen_nbrs(cur)
                    prev, cur = cur, (a if a != prev else b)
                if not inside(cur):
                    reached_outside = True
            if not reached_outside:
                return False
            seen |= component
        return True

    def clue_stretch_length():
        """N5: number of cells in the ground stretch through the clue cell."""
        stretch = {clue_cell}
        for first in chosen_nbrs(clue_cell):
            prev, cur = clue_cell, first
            while not is_water(cur) and cur not in stretch:
                stretch.add(cur)
                a, b = chosen_nbrs(cur)
                prev, cur = cur, (a if a != prev else b)
        return len(stretch)

    search(0)
    if counters is not None:
        counters['nodes'], counters['leaves'] = nodes, leaves
    return pictures


def describe(picture, L):
    """Summarise a local picture: its paths, each as (side it enters, side it leaves, cells)."""
    k = tile_size(L)

    def inside(cell):
        return 0 <= cell[0] < k and 0 <= cell[1] < k

    def side_of(outside_cell):
        r, c = outside_cell
        return 'N' if r < 0 else 'S' if r >= k else 'W' if c < 0 else 'E'

    adj = {}
    for a, b in picture:
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)
    starts = sorted(cell for cell in adj if not inside(cell))
    paths, used = [], set()
    for s in starts:
        if s in used:
            continue
        prev, cur, walk = s, adj[s][0], []
        while inside(cur):
            walk.append(cur)
            a, b = adj[cur]
            prev, cur = cur, (a if a != prev else b)
        used.update((s, cur))
        paths.append((side_of(s), side_of(cur), walk))
    return paths


def canonical_picture(L, closed, side_a, side_b):
    """The intended path: straight in along one arm, through the centre, straight out along
    another arm, with the two crossings."""
    from .metacell import STEP
    m, k = L + 1, tile_size(L)
    edges = set()
    for side in (side_a, side_b):
        dr, dc = STEP[side]
        line = [(m + i * dr, m + i * dc) for i in range(0, L + 3)]   # centre ... ring ... outside
        edges.update(edge(line[i], line[i + 1]) for i in range(len(line) - 1))
    return frozenset(edges)
