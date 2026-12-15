# Water Walk is ASP-complete: draft proof

Status: DRAFT v0.1, 18 November 2026. Written with AI assistance. Not yet reviewed by an
independent expert. Every computer-checked statement below can be re-run from this folder;
see "How to re-run the evidence" at the end.

## 1. Statement

**Theorem.** The solution-search problem for the pencil puzzle Water Walk is ASP-complete.
It stays ASP-complete when every clue is 7 and the ground cells form disjoint T-shapes.

Consequences (true of every ASP-complete problem, Yato and Seta 2003): given a Water Walk
puzzle and one solution, deciding whether a second solution exists is NP-complete, and
counting solutions is #P-complete.

This answers, for Water Walk, the question left open in the conclusion of
Eua-anant, Apinyanon, Jirachaisri, Ruangsuksriwong and Ruangwises, arXiv:2510.21938v2
("Establishing such uniqueness would imply the ASP-completeness of these puzzles").
Their tile (Figure 8) is the case L = 1 of the family below; the proof uses L = 3.

## 2. Definitions

### 2.1 Water Walk

Rules as implemented on puzz.link (id `waterwalk`; engine source
`references/pzprjs_excerpts/icewalk.js`, checklist at "AnsCheck"; official text in
`references/pzprjs_excerpts/rules.en.excerpt.yaml`):

An instance is a rectangular grid in which every cell is water or ground, and some ground
cells carry a positive integer (a clue). A solution is a set of unit segments joining the
centres of orthogonally adjacent cells such that

- (R1) the segments form exactly one closed loop that does not branch or cross itself
  (every cell is touched by 0 or 2 segments, and the segments are connected);
- (R2) every clue cell is on the loop;
- (R3) the loop never passes through more than 2 water cells in a row;
- (R4) for every clue cell, the maximal run of consecutive ground cells of the loop that
  contains it has exactly as many cells as the clue says.

Two solutions are the same when they use the same set of segments. The loop has no
direction and need not visit every cell.

We call a maximal run of consecutive ground cells of the loop a *ground stretch*.

### 2.2 ASP-completeness

An ASP reduction from search problem A to search problem B is a polynomial-time map from
instances of A to instances of B together with, for each instance, a polynomial-time
computable bijection between the solutions of the instance and the solutions of its image.
A problem is ASP-complete if it is in FNP and every problem in FNP has an ASP reduction to
it (Yato and Seta 2003). ASP reductions compose, so it suffices to reduce from one
ASP-complete problem.

### 2.3 The source problem

A *rectangular grid graph* has as vertices all lattice points of an r x c rectangle and as
edges all pairs at distance 1. A *spanning subgraph* keeps all vertices and some edges.

**Theorem 4.9 of MIT Hardness Group, Brunner, Chung, Demaine, Diomidova, Hendrickson,
Tockman (FUN 2024; arXiv:2405.08377).** Finding Hamiltonian cycles in an undirected
max-degree-3 spanning subgraph of a rectangular grid graph is ASP-complete.

We call a spanning subgraph G of the r x c grid graph (r, c >= 2) a *source graph* if every
vertex has degree 2 or 3 in G. An instance in which some vertex has degree 0 or 1 has no
Hamiltonian cycle; the reduction maps it to a fixed Water Walk instance with no solution
(for example a 1 x 1 board whose only cell is ground with clue 2), and the bijection between
two empty solution sets is trivial. From now on G is a source graph.

## 3. The tile

Fix an arm length L >= 1 and put k = 2L + 3, m = L + 1. The tile T(L, X), for a side X in
{N, E, S, W} called its *closed side*, is a k x k block of cells:

- the *centre* (m, m) is ground and carries the clue 2L + 1;
- for each of the three sides s other than X (the *open sides*), the *arm* A_s consists of
  the L ground cells at distance 1, 2, ..., L from the centre in direction s;
  the cell at distance L is the *tip* of the arm;
- every other cell is water. In particular the whole outer ring of the tile is water.
  The ring cell at distance L + 1 from the centre in direction s is the *exit cell* e_s;
  it is the only ring cell adjacent to the tip of A_s.

T(3, W), the tile used in the proof (`.` ground, `7` the clue, `~` water):

```
~ ~ ~ ~ ~ ~ ~ ~ ~
~ ~ ~ ~ . ~ ~ ~ ~
~ ~ ~ ~ . ~ ~ ~ ~
~ ~ ~ ~ . ~ ~ ~ ~
~ ~ ~ ~ 7 . . . ~
~ ~ ~ ~ . ~ ~ ~ ~
~ ~ ~ ~ . ~ ~ ~ ~
~ ~ ~ ~ . ~ ~ ~ ~
~ ~ ~ ~ ~ ~ ~ ~ ~
```

For two open sides s, t the *straight path* P(s, t) of the tile is: the segment from the
cell outside the tile to e_s, then e_s, the arm A_s from tip to centre, the centre, the arm
A_t from centre to tip, e_t, and the segment from e_t to the cell outside the tile.
A tile has exactly three straight paths.

## 4. The construction

**Choosing the closed sides** (Tang 2022; restated in Section 5 of the MIT paper).
Let H be the graph on the same vertices whose edges are the grid edges missing from G.
A vertex with q grid neighbours has degree q - deg_G(v) <= 4 - 2 = 2 in H, so H is a
disjoint union of paths and cycles. Orient each path and each cycle consistently; then every
vertex has at most one incoming and at most one outgoing H-edge. For a vertex v:

- if deg_G(v) = 3, v has exactly one side without a G-edge; close that side;
- if deg_G(v) = 2, v has two sides without a G-edge. If one of them carries v's incoming
  H-edge, close it. Otherwise each of the two sides either carries v's outgoing H-edge or
  faces the outside of the board, and at most one carries the outgoing edge; close a side
  that faces the outside.

*Claim A.* For grid neighbours u, v: the tiles of u and v are both open on their common
side if and only if uv is an edge of G.
*Proof.* A closed side never carries a G-edge, so if uv is in G both are open there.
If uv is not in G it is an H-edge, oriented say from u to v. It is v's incoming H-edge.
If deg_G(v) = 3 it is v's only side without a G-edge, hence closed. If deg_G(v) = 2 the
rule closes the side of the incoming edge. Either way v is closed towards u. QED

(The program `checker/metacell.py`, function `closed_sides`, implements this rule and
re-checks Claim A on every graph it is given.)

**The instance W(G).** Replace each vertex (i, j) of G by the tile T(3, X) with X its closed
side, placed with its top-left cell at (9i, 9j). W(G) is a 9r x 9c Water Walk board.
It is computable in polynomial time. All clues are 7.

## 5. The local lemma

Fix a solution S of W(G) and one tile. The *local picture* of S at the tile is the set of
segments of S that touch at least one cell of the tile. A segment between a ring cell of
the tile and a cell outside the tile is called a *crossing*.

Facts about the surroundings of a tile, in any W(G):

- (E1) every cell outside the tile and adjacent to it is water (it lies on the ring of a
  neighbouring tile), or does not exist (edge of the board);
- (E2) S is not contained in the tile (r, c >= 2, so there are at least 4 tiles, and S
  passes through every clue).

Properties of the local picture that follow from R1-R4, E1, E2:

- (N1) every cell of the tile is touched by 0 or 2 segments of the picture (R1);
- (N2) the picture contains no closed loop (R1 and E2), so it is a set of disjoint paths,
  each beginning and ending with a crossing;
- (N3) the centre is touched by 2 segments (R2);
- (N4) no water cell x of the tile has two water cells as its two neighbours along the loop,
  where cells outside the tile count as water (R3 and E1: otherwise the neighbours and x
  are 3 water cells in a row);
- (N5) the ground stretch through the centre has exactly 2L + 1 cells (R4). Ground cells are
  not on the ring, so this stretch lies inside the tile.

**Local Lemma.** Let L >= 3. A set of segments that satisfies N1-N5 at the tile T(L, X) is
one of the three straight paths of the tile. For L = 1 and L = 2 this is false.

*Proof by exhaustive search (L = 3 and L = 4, all four closed sides).* The program
`checker/waterwalk_local.py` enumerates every set of segments satisfying N1-N5 by trying
every choice segment by segment, abandoning a branch only when N1, N3 or N4 already fails
at a cell all of whose segments are decided, or when a closed loop has already formed.
Result (`evidence/waterwalk_local_lemma.txt`):

| L | tile | clue | local pictures | per pair of sides (adjacent, adjacent, opposite) | locally unique |
|---|------|------|----------------|--------------------------------------------------|----------------|
| 1 | 5 x 5 | 3 | 7 | 2, 2, 3 | no |
| 2 | 7 x 7 | 5 | 11 | 3, 3, 5 | no |
| 3 | 9 x 9 | 7 | 3 | 1, 1, 1 | yes |
| 4 | 11 x 11 | 9 | 3 | 1, 1, 1 | yes |

The row L = 1 reproduces the counts stated in arXiv:2510.21938 for its Figure 8 ("two
different paths between exits on adjacent sides, and three between exits on opposite sides").

*Proof by hand (all L >= 3).*

Step 1: crossings happen only at exit cells. Let x be a ring cell with a crossing. Its
neighbour across the crossing is water (E1), so by N4 its other neighbour along the loop is
ground. (If x is a corner with two crossings, both neighbours are water, contradicting N4.)
The only ring cells adjacent to a ground cell are the exit cells, and the ground cell is
the tip. So x = e_s for an open side s, and the loop passes outside, e_s, tip of A_s.

Step 2: the stretch through the centre is two full arms. The ground cells of the tile form
a tree: three paths of L cells attached to the centre. A ground stretch is a path in this
tree. A path through the centre meets at most two arms and has at most L cells in each, so
it has 2L + 1 cells (N5) only if it consists of the centre and two complete arms A_s, A_t.
The stretch is maximal, so from each of the two tips the loop continues into a water cell.

Step 3: from a tip the loop goes straight out. Let a be the tip of A_s and w the water cell
the loop enters after a. The water neighbours of a are e_s and the two cells b, b' beside a.

- If w = e_s: the next cell is the outside cell (a crossing, as claimed), or a ring
  neighbour q of e_s. In the second case e_s and q are two water cells in a row, so by N4
  (applied to q) the cell after q is ground. But the neighbours of q are ring cells, an
  outside cell, and b or b', all water. Contradiction.
- If w = b (the case b' is symmetric): the neighbours of b other than a are the ring cell
  diagonal to a, the cell b2 one step further from the arm, and the cell d beside the arm
  cell at distance L - 1. All three are water (for d this uses L >= 2). So the next cell v
  is water, and by N4 (applied to v) the cell after v is ground. The ring cell has no
  ground neighbour. The cell b2 has no ground neighbour when L >= 2: apart from b and a ring
  cell, its neighbours lie in neither the row nor the column of the centre, and every ground
  cell lies in one of those. The only ground neighbour of d, when L >= 3, is the
  arm cell at distance L - 1, which already has its two loop neighbours inside the stretch.
  (When L = 2, d is also adjacent to the first cell of a perpendicular arm: this is the
  extra path that makes L = 2 fail.) Contradiction.

Hence the loop runs outside, e_s, A_s, centre, A_t, e_t, outside: the picture contains the
straight path P(s, t).

Step 4: nothing else. Suppose the picture has a segment not in P(s, t). By N2 it lies on a
path of the picture that begins and ends with crossings, and this path is disjoint from
P(s, t) (N1). By Step 1 its two crossings are at exit cells, each exit cell has one
crossing, and e_s, e_t are used by P(s, t). Only one exit cell is left, but the path needs
two different crossings. Contradiction. QED

## 6. Proof of the theorem

Let G be a source graph and W = W(G).

**From cycles to solutions.** Let C be a Hamiltonian cycle of G. For each vertex v, C uses
two G-edges at v, towards open sides s, t of v's tile (a closed side carries no G-edge).
Let f(C) be the union over all v of the straight paths P(s, t). If uv is an edge of C, the
crossing of u's straight path towards v and the crossing of v's straight path towards u are
the same segment (both exit cells lie in the middle of the common side). So f(C) is a set of
segments in which the tiles are linked up exactly as C links the vertices: one closed loop,
touching each cell at most twice, with no branch or crossing (R1). It passes through every
centre (R2). Along it, water cells occur only in pairs "exit cell, exit cell" between two
tips (R3). The ground stretch through each centre is two arms and the centre, 7 cells (R4).
So f(C) is a solution of W.

**From solutions to cycles.** Let S be a solution of W. By the Local Lemma (L = 3) the local
picture of S at every tile is a straight path. In particular S has exactly two crossings at
each tile, both at exit cells. A crossing between the tiles of u and v belongs to both local
pictures, so both tiles have an exit cell there, so both are open on their common side, so
uv is an edge of G (Claim A). Let g(S) be the set of these edges. Every vertex has exactly
two of them, and they connect all vertices because S is one loop through all tiles.
So g(S) is a Hamiltonian cycle of G.

**Bijection.** f(g(S)) = S because S is the union of its local pictures, each of which is
the straight path determined by the two crossings. g(f(C)) = C by construction. Both maps
are computable in polynomial time.

**Membership in FNP.** A solution is a set of at most 2 * (number of cells) segments, and
R1-R4 can be checked in polynomial time.

So G -> W(G) with f, g is an ASP reduction from the problem of Theorem 4.9 to Water Walk,
and Water Walk is ASP-complete. In the terms of the MIT paper, T(3, X) is a parsimonious
undirected T-metacell and the result is an instance of their Corollary 5.1. QED

## 7. Computer evidence beyond the proof

| What | Result | File |
|---|---|---|
| Single-tile exhaustive search, L = 1..4 | table in Section 5 | `evidence/waterwalk_local_lemma.txt` |
| Whole-board check: for every source graph on 2x2, 2x3, 3x3, 2x4, 2x5, 3x4, 2x6 grids (206 graphs, 67 Hamiltonian cycles in total) count solutions of W(G) and compare with the number of Hamiltonian cycles | equal for all 206 graphs with L = 3 and L = 4; unequal for L = 1 and L = 2 whenever a cycle exists | `evidence/waterwalk_parsimony_small.txt` |
| Fast solver against slow reference solver on 3000 random boards up to 5x5 | 418,134 solutions, 0 differences | printed by the cross-check in the AI-use log |
| This project's rule checker against an independently written one (`research/rules/waterwalk_fixture_check.py`, which also reproduces the engine's verdict on all 10 of the engine's own test boards) | see file | `evidence/waterwalk_cross_validation.txt` |

The two computations are independent of each other in method: the whole-board counts use a
SAT solver, the single-tile counts use plain exhaustive search. They agree numerically:
e.g. for L = 1 the 2 x 3 outer cycle has 2^4 * 3^2 = 144 solutions, for L = 2 it has
3^4 * 5^2 = 2025.

## 8. What has not been checked

- No independent expert has read this proof.
- The rules in Section 2.1 were read from the puzz.link engine source and rules text. The
  inventor's original statement (Martin Ender, Broken Sign Games) has not been compared
  line by line yet.
- Whether someone has already announced this result elsewhere: arXiv was searched on
  17 November 2026 (no paper found); a wider search is in progress.
- Minimality: we do not know whether a locally unique tile smaller than 9 x 9 exists.

## 9. How to re-run the evidence

From the project folder (Python 3; the whole-board check needs `pip install python-sat`):

```
python3 -m checker.experiments.waterwalk_local_lemma        # Section 5 table, about 3 minutes
python3 -m checker.experiments.waterwalk_parsimony          # whole-board check, under 1 minute
python3 -m checker.experiments.waterwalk_cross_validation   # checker vs independent checker
python3 -I research/rules/waterwalk_fixture_check.py        # independent checker vs engine tests
```

## References

- P. Eua-anant, P. Apinyanon, T. Jirachaisri, N. Ruangsuksriwong, S. Ruangwises.
  NP-Completeness Proofs of All or Nothing, Water Walk, and Remembered Length Using the
  T-Metacell Framework. arXiv:2510.21938v2, 2026.
- MIT Hardness Group, J. Brunner, L. Chung, E. D. Demaine, J. Diomidova, D. Hendrickson,
  A. Tockman. ASP-Completeness of Hamiltonicity in Grid Graphs, with Applications to Loop
  Puzzles. FUN 2024, LIPIcs 291, 23:1-23:20. arXiv:2405.08377.
- H. Tang. A Framework for Loop and Path Puzzle Satisfiability NP-Hardness Results.
  arXiv:2202.02046, 2022.
- T. Yato, T. Seta. Complexity and Completeness of Finding Another Solution and Its
  Application to Puzzles. IEICE Trans. Fundamentals E86-A(5):1052-1060, 2003.
- puzz.link, Water Walk rules: https://puzz.link/rules.html?waterwalk ; engine source
  https://github.com/robx/pzprjs (commit 028ca1e, file src/variety/icewalk.js).
