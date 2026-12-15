# All or Nothing: working notes (18 November 2026)

Status: OPEN. No tile with a complete proof yet. What is established so far:

## 1. The published tile, measured

File: `checker/experiments/allornothing_published_tile.py`, output
`evidence/allornothing_published_tile.txt`. The 11 x 11 tile of arXiv:2510.21938 (Figure 3,
read from the TikZ source) has a white region of 71 cells that the loop must cover in one
pass. Number of Hamiltonian paths of that region between the middle exit cells:
left-top 694, top-right 593, left-right 853. For ASP-completeness each must be 1.

## 2. Shapes with one path per pair of ports exist, and are small

File: `checker/experiments/allornothing_tile_search.py`, output
`evidence/allornothing_tile_search_7.txt`. Family: 7 x 7 tile, the white region W touches
the border only at three 2 x 2 "port blocks" (port cell in the middle of a side plus a
companion cell, always on the same rotational side). All 524,288 choices of the other
interior cells were tried. Exactly 3 shapes have one Hamiltonian path for each of the three
port pairs. The smallest (23 cells; `P` port, `.` white, `#` not white):

```
# # . P # # #
# # . . . . #
# # . . # . .
P . . . . . P
. . . . . . #
# # # # # # #
# # # # # # #
```

## 3. Why that is not yet a proof: the walls

In All or Nothing every cell belongs to a region. The cells of a tile that are not white
("walls") must never be visited by the loop. The published tile achieves this with regions
that have three dead-end cells. The shapes found in section 2 have thick walls with no such
feature, and the white region of the 23-cell shape has Hamiltonian paths that END at cells
next to a wall (39 pairs of end cells in total, only 3 of them port pairs), so a loop could in
principle leave the white region into a wall.

## 4. A clean sufficient condition ("sealed" tiles)

The loop covers a visited region by one Hamiltonian path and can leave the region only from
the two END cells of that path. So walls can never be entered if:

- (S1) every Hamiltonian path of W between two cells on the outer boundary of W joins two
  ports, with exactly one path per pair of ports;
- (S2) every neighbour of a port inside the tile is white;
- (S3) the cell that a neighbouring tile's unused port faces is white, or is a single wall
  cell all of whose other neighbours are white cells that can never be end cells.

Useful fact for S1: colour the cells like a chessboard. If W has an odd number of cells and
one more cell of colour Y than of colour X, both ends of every Hamiltonian path have colour
Y. So X-coloured boundary cells are harmless, and a one-cell region completely surrounded by
W ("hole") can never be visited at all.

## 5. Searches for sealed tiles so far (all negative)

| Family | Size | Candidates | Result | File |
|---|---|---|---|---|
| three-cell-wide exits, free interior | 7 x 7 | 2 x 16,384 | none has even one path per port pair | `evidence/allornothing_sealed_search_7.txt` |
| diamond with holes | 7 x 7 | 84 | none | `evidence/allornothing_diamond_search.txt` |
| diamond with holes | 9 x 9 | 12,870 | none | same |

## 6. Next steps

1. Larger sealed families (9 x 9 and 11 x 11 with free interior need a smarter search than
   trying every shape: SAT with counterexample-guided refinement, or local search).
2. Alternatively keep a shape from section 2 and give its walls dead-end cells, as the
   published tile does; this means enlarging the tile and re-checking uniqueness.
3. Use separate two-exit tiles for degree-2 vertices, which removes unused ports and with
   them condition S3.
4. If no tile is found: state precisely which families and sizes were exhausted. That is a
   rigorous negative result in the sense of the project brief.

The rules used here are documented in `research/rules/nothing.md` (written independently
from the puzz.link engine source; its checker reproduces the engine's verdict on all 8 of the
engine's test boards).
