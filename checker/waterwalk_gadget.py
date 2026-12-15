"""T-metacells for Water Walk.

The tile with arm length L is a (2L+3) x (2L+3) block. Its centre cell is ground and carries
the clue 2L+1. Three straight arms of L ground cells leave the centre towards the three
sides that have exits. Every other cell, including the whole outer ring, is water.

  L = 1 is the tile published in arXiv:2510.21938 (Figure 8): 5 x 5, clue 3.
  L = 3 is the tile proposed in this project: 9 x 9, clue 7.
"""

from .metacell import SIDES, STEP, closed_sides
from .waterwalk import WaterWalk


def tile_size(L):
    return 2 * L + 3


def tile_cells(L, closed):
    """Ground cells and clue of one tile whose closed side is `closed` ('N','E','S','W').

    Returns (ground_cells, clue_cell, clue_value) in the tile's own coordinates."""
    m = L + 1
    ground = {(m, m)}
    for side in SIDES:
        if side == closed:
            continue
        dr, dc = STEP[side]
        for i in range(1, L + 1):
            ground.add((m + i * dr, m + i * dc))
    return ground, (m, m), 2 * L + 1


def build_instance(rows, cols, g_edges, L):
    """The Water Walk instance obtained from the source graph G by replacing each vertex
    with a tile of arm length L. Returns (puzzle, closed) where closed[v] is v's closed side."""
    closed = closed_sides(rows, cols, g_edges)
    k = tile_size(L)
    ground, clues = set(), {}
    for (i, j), side in closed.items():
        cells, clue_cell, value = tile_cells(L, side)
        for (r, c) in cells:
            ground.add((i * k + r, j * k + c))
        clues[(i * k + clue_cell[0], j * k + clue_cell[1])] = value
    all_cells = {(r, c) for r in range(rows * k) for c in range(cols * k)}
    return WaterWalk(rows * k, cols * k, frozenset(all_cells - ground), clues), closed
