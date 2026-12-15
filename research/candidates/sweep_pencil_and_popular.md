# Sweep: pencil puzzles and popular app / newspaper puzzles whose complexity is open and might be polynomial

Date: 19 November 2026. Status: finished sweep (about 37 sources opened; the budget was about 30).

How to read this file
- "Source says" = copied from the paper. Quotes were copied from the paper's LaTeX source
  (arXiv e-print) or from the PDF text, so they are verbatim. Where a LaTeX macro or a piece
  symbol had to be written out, it is in [square brackets].
- "My judgement" = my own reasoning, not checked by anyone and not from the source.
- Nothing here was tested with code. No brute-force evidence exists yet for any candidate.

Summary: six candidates, best first. Only the first three have a real reason to expect a
polynomial algorithm (the authors say so). Candidates 4 to 6 are honest "open, could go either way".
Two tempting problems were rejected because they are already NP-complete (see the end).

| # | Problem | Source year | Authors expect P? | My P-plausibility (1-5) | Feasible in 2.5 weeks (1-5) |
|---|---|---|---|---|---|
| 1 | Solo Chess, unlimited moves: one uncapturable king (or pawn) + rooks | 2023 | yes ("we suspect") | 4 | 3 |
| 2 | Hexasort (Empty variant), constant threshold and constant number of colours | 2026 | hinted (they name the lemma to use) | 4 | 3 |
| 3 | The Witness panels with a constant number of rows | 2018/2020 | yes ("we conjecture") | 5 | 4 |
| 4 | Tetris clearing with only O (2x2 square) pieces | 2026 | yes ("plausibly in P") | 3 | 2 |
| 5 | The Witness with stars of one colour only | 2018/2020 | no opinion | 2 | 2 |
| 6 | Slant without the no-loop rule, on a subset of the vertex classes | 2025 | no opinion | 2 | 3 |

---

## 1. Solo Chess with unlimited moves: {one uncapturable king, rooks} and {one uncapturable pawn, rooks}

Source: Brunner, Chung, Coulombe, Demaine, Gomez, Lynch, "Complexity of Solo Chess with Unlimited
Moves", arXiv:2302.01405 (Feb 2023; proceedings version in LNCS 14364).
URL opened: https://arxiv.org/abs/2302.01405 (LaTeX source read).

Rules. Pieces of one colour stand on an n x n board. Every move must be a capture (a piece moves
as in chess onto a square holding another piece and removes it). The puzzle is solved when one
piece is left. There is no limit on how often a piece moves. In the open cases there is exactly
one king (or one pawn) that may never be captured and must be the last piece; all other pieces
are rooks. Rooks are blocked by pieces in between, as in chess.

Source says (Section "Open Problems"): "Our results in Table [1] leave open the complexity of two
cases: [{one king, rook}] and [{one pawn, rook}]. We suspect that both of these problems can be
solved in polynomial time, essentially because a king or pawn cannot slip by a rook, but it
remains to generalize the algorithm in Section [2.3]."

Known results (from the same paper): any single piece type is polynomial (solvable iff the
"immediate capture graph" has a spanning in-arborescence). Two capturable types: NP-complete for
every pair of standard pieces. With one uncapturable "hero": polynomial when every hero move is
also a villain move and villains are symmetric (king+queens, pawn+queens, pawn+bishops,
rook+queens, bishop+queens); NP-complete for king+pawns, king+knights, king+bishops and all
remaining pairs. King+rooks and pawn+rooks are the only two cells marked OPEN in their table.

My judgement, why it may be polynomial: the solved cases reduce to graph reachability
(arborescences and directed walks in capture graphs), and the authors already have a long
algorithm for the neighbouring cases. For pawn+rooks the pawn's route is monotone (one row up per
capture), which suggests a dynamic programme over rows.

Red flags: the hero walks a simple path through occupied squares, and king+bishops,
king+knights and king+pawns are all NP-complete, so the king+rook case sits right next to
hardness results. "We suspect" is not a proof sketch. The existing algorithm (their Section 2.3)
is several pages of lemmas and needs the hero's moves to be villain moves, which fails here
(a king or pawn captures diagonally, a rook does not).

Already solved? Semantic Scholar lists three citing papers (checked 19 Nov 2026); none treats
this case. The 2026 follow-up "Completing the Complexity Classification of 2-Solo Chess: Knights
and Kings are Hard" (arXiv:2603.01675, FUN 2026) is about the two-moves-per-piece version and
mentions the unlimited version only as related work. A web search found no resolution.

Brute force: easy (state = set of occupied squares + piece types; boards up to about 4x5 by plain search).

## 2. Hexasort: Empty variant with constant threshold t and constant number of colours

Source: "Hexasort -- The Complexity of Stacking Colors on Graphs", arXiv:2603.01244 (March 2026),
also FUN 2026 (LIPIcs vol. 366, paper 26). URL opened: https://arxiv.org/abs/2603.01244 (LaTeX source read).

Rules (the paper's model of the mobile game). Given a graph, a threshold t, and a sequence of
stacks, each with a colour and a height. Stacks must be placed one at a time, in the given order,
on empty vertices. When a stack is placed, all neighbouring stacks of the same colour move onto
it (heights add). If the total reaches t, the stack vanishes. "Fitting": can the whole sequence
be placed? "Empty": can it be placed so that the board is empty at the end?

Source says (Conclusion): "We leave as an open question whether [Empty Hexasort] becomes tractable
when bounding both the threshold and the number of colors, e.g. by using [the lemma on disjoint spiders] as we did
for the [Fitting] case." And for the other variant: "We leave the complexity of the case where
$t$ is bounded by a constant as open question."

Known results (same paper): Empty is weakly NP-hard with one colour on two disjoint edges (large
numbers), strongly NP-hard on trees of bounded height or bounded degree. Both variants are solved
by dynamic programming in time O(|S| (|C| t)^|V|). Fitting is fixed-parameter tractable in
(colours, threshold). Empty is always solvable (unless trivially impossible) when the graph
contains |C| disjoint copies of a small 6-vertex "spider".

My judgement, why it may be polynomial: with t and |C| constant there are only constantly many
stack types. If the graph has |C| disjoint spiders the answer is immediate. Otherwise a maximal
set of disjoint spiders has fewer than |C| members, so deleting at most 6(|C|-1) vertices leaves
a graph with no such spider, whose components are paths, cycles, star-like pieces and bounded
pieces. A counting dynamic programme over "how many components of each type are in each state"
looks plausible. The authors name exactly this as the missing step: "The main challenge here is
arguing that any graph containing only a few copies of this more involved structure needs to
have a simple structure itself."

Red flags: the result would be "polynomial for each fixed t and |C|", not polynomial in general
(the general problem is NP-hard). Long paths have exponentially many configurations, so the
counting argument needs a normal-form lemma that I have not found. The second open question
(Fitting with constant t but unboundedly many colours, arbitrary graph) looks more like an
NP-hard placement problem to me; I would not start there.

Already solved? The paper is eight months old; Semantic Scholar lists no citing papers; web search found nothing.

Brute force: easy (the paper's own DP; small graphs with up to about 8 vertices).

## 3. The Witness panels with a constant number of rows

Source: Abel, Bosboom, Coulombe, Demaine, Hamilton, Hesterberg, Kopinsky, Lynch, Rudoy, Thielen,
"Who witnesses The Witness? Finding witnesses in The Witness is hard and sometimes impossible",
arXiv:1804.10193 (FUN 2018; journal version Theoretical Computer Science 2020).
URL opened: https://arxiv.org/abs/1804.10193 (LaTeX source read).

Rules. On a rectangular grid, draw a simple path along grid edges from a start circle to an end
cap. Clues constrain the path: broken edges may not be used; hexagons (on vertices or edges) must
be visited; a triangle clue with k triangles in a cell means the path uses exactly k of that
cell's four edges; the path cuts the cells into regions, and each region must not contain squares
of two different colours; a star must share its region with exactly one other clue of its colour.

Source says (Section "Open Problems"): "We conjecture that many Witness puzzles can be solved in
polynomial time (XP) when there are a constant number of rows in the puzzle, using dynamic
programming over the possible vertical cross-sections and how they are topologically connected
on either side. In particular, we believe this to be possible for broken edges, hexagons,
triangles, squares, stars, and constant-sized polyominoes and antipolyominoes."

Known results (same paper): almost every clue type alone is NP-complete on unbounded boards;
unbounded polyomino clues are NP-hard already on 2 x n boards; antibody clues are Sigma_2-complete.

My judgement, why it should be polynomial: this is a standard "frontier" dynamic programme. A
vertical cut through a board with k rows meets at most k+1 horizontal edges; the state records
which of them the path uses, how the path strands are connected on the left, which regions touch
the cut and what each region still needs. For broken edges, hexagons, triangles and squares the
state space depends only on k.

Red flags: it is the least surprising result on this list; an expert may call it folklore. Stars
with an unbounded number of colours are the one non-routine part (a region can have many colours
"waiting for their second star", so the state is not obviously polynomial); restricting to a
constant number of colours avoids this. The source is from 2018/2020, older than preferred.

Already solved? Semantic Scholar lists 12 citing papers (checked 19 Nov 2026); none proves this.
A web search found nothing. I could not rule out an unpublished or thesis-level proof.

Brute force: easy (enumerate simple paths on boards up to about 4x6 and compare with the DP).

## 4. Tetris clearing with only O pieces (2x2 squares)

Source: MIT Hardness Group, Brunner, Demaine, Hendrickson, Li, "Tetris Is Hard with Just One Piece
Type", FUN 2026 (LIPIcs vol. 366, paper 32), full version arXiv:2603.09958.
URLs opened: https://drops.dagstuhl.de/storage/00lipics/lipics-vol366-fun2026/LIPIcs.FUN.2026.32/LIPIcs.FUN.2026.32.pdf
and https://arxiv.org/abs/2603.09958 (LaTeX source read).

Rules. Standard Tetris on a board with some cells already filled. The input is a number of O
pieces. Each piece falls, can be shifted left/right while falling, locks when it lands, and full
rows disappear with everything above moving down. Clearing: can the board be made empty?

Source says (Section "Open Problems"): "For tetromino piece types, the main open problems of
interest are the computational complexity of Tetris clearing and survival for [O] pieces. For
clearing, while [O] pieces cannot rotate, thus simplifying the problem (as there are no spins
involving [O] pieces) and leading us to believe that this is plausibly in P, it is still not
straightforward to prove due to the row-clearing mechanic."
Also still open per the same paper: "(The only remaining open problem is surviving a sequence of
unrotatable dominoes.)"

Known results (same paper): clearing and survival are NP-hard for every other single tetromino
type; polynomial algorithms for dominoes under a simple rotation model and for 1 x k pieces when
the top k-1 rows are empty. For O-piece survival the authors expect NP-hardness.

My judgement: O pieces have a strong parity structure (each covers two adjacent columns and two
rows), which is the kind of invariant that gives clean characterisations. But line clears shift
the vertical alignment, and the starting board is arbitrary.

Red flags: Tetris proofs are long and depend on exact movement rules; packing 2x2 squares is
NP-hard in related settings (the authors cite this for survival); this is a video game rather
than a pencil puzzle, so it is at the edge of this sweep's scope.

Already solved? Published 2026; nothing newer found.

Brute force: medium (need a faithful falling/sliding model; boards up to about 6 columns x 8 rows).

## 5. The Witness with stars of a single colour

Source: same paper as candidate 3 (arXiv:1804.10193). In its results table "Stars, 1 color" is marked OPEN.

Rules. Cells of a rectangular grid may contain a star. Draw a simple path from the start circle
to the end cap. The path cuts the board into regions. Every region must contain either no star or
exactly two stars.

Source says (Open Problem 2): "Is it NP-hard to solve Witness puzzles containing only a constant
number of colors of stars? Or just a single color of stars?" Also: "For stars, we do not know
whether one or any constant number of colors are hard."

Known results: stars with unboundedly many colours are NP-complete; squares with one colour are
trivially solvable, with two colours NP-complete.

My judgement: the "exactly two per region" rule is a pairing condition, and the number of stars
must be even, so a parity or matching characterisation is conceivable. I have no concrete
algorithm. The authors phrase the question as "is it NP-hard?", which suggests they lean towards
hardness.

Red flags: the regions are created by one simple path, a global non-crossing constraint of the
kind that usually gives NP-hardness (two-colour squares are hard for this reason). No positive
evidence for P.

Already solved? Not in the 12 citing papers on Semantic Scholar; web search found nothing.
(The same paper also leaves open "only hexagons on vertices", but that is a Hamiltonian-path-like
problem in a full grid; not recommended.)

Brute force: easy.

## 6. Slant (Gokigen Naname) without the no-loop rule, on a subset of the vertex classes

Source: Lynch, Spalding-Jamieson, "Slant/Gokigen Naname is NP-complete, and Some Variations are
in P", arXiv:2502.13536 (Feb 2025). URL opened: https://arxiv.org/abs/2502.13536 (LaTeX source read).

Rules. Put one diagonal in every cell of a grid. A number on a grid vertex says how many
diagonals touch it. In the real puzzle the diagonals must not form a loop; the open variants drop
that rule or restrict which vertices may carry numbers. The vertices fall into four classes by
the parities of their coordinates.

Source says (Conclusion): "This combination of results leaves open the question of exactly how
many/which classes of constraints are needed for NP-completeness." and "It would be very
interesting to know, for example, if the problem is still hard without the cycle constraint, or
if we only need the cycle constraint and vertex constraints in the primal graph".

Known results (same paper): full Slant is NP-complete; any two of the five constraint classes
(four vertex classes plus the loop rule) are polynomial; puzzles with only 0 and 4 clues are easy.

My judgement (unverified sketch): flipping the meaning of the diagonal on a checkerboard pattern
turns the no-loop-rule-free puzzle into "fill a 0/1 grid so that given 2x2 windows have given
sums". With all four vertex classes I can sketch wires (a window with sum 1 and two forced
zeros), fan-out and a one-in-three clause (a window with sum 1 and one forced zero), so I expect
the four-class version without the loop rule to be NP-complete. That would answer the authors'
question, but in the "hard" direction. With two classes it is a flow problem (their result). The
three-class version without the loop rule is the only place where a new polynomial result might
hide, and I have no evidence either way. "Loop rule plus the two primal classes" asks for a
spanning tree with prescribed degrees, which is Hamiltonian-path-like and almost certainly hard.

Red flags: as above; a standard gadget reduction probably handles the main question.

Already solved? Semantic Scholar lists no citing papers; web search found nothing.

Brute force: easy (also a direct SAT or integer-programming encoding).

---

## Looked at and rejected

- Spiral Galaxies (Tentai Show) with galaxies of size at most 3. Posed as open in Fertin,
  Jamshidi, Komusiewicz, "Towards an algorithmic guide to Spiral Galaxies" (TCS 2015): "is the
  problem of finding a solution with galaxies of size at most three polynomial-time solvable?"
  It looks like a matching problem, but it is ALREADY RESOLVED as NP-complete: Demaine, Loeffler,
  Schmidt, "Rectangular Spiral Galaxies are Still Hard" (arXiv:2110.00058) prove hardness "even
  when only 1x1, 1x3, and 3x1 rectangles are possible". Sizes 4 to 6 are then hard as well or moot.
- Hashiwokakero (Bridges) without the connectivity rule: a web search summary reports it is
  NP-complete (Coelho et al., arXiv:1905.00973); I did not open that paper.
- Kakuro with digits 1 to 3: ASP-complete (arXiv:2603.03098, 2026).
- Ball sort / water sort (Ito et al., arXiv:2202.09495): capacity 2 is polynomial, general case
  NP-complete with capacity growing. Constant capacity 3 or more looks unresolved, but the paper
  does not state it as an open problem, so it does not meet the "source says open" rule.
- Matching Match puzzle (FUN 2024): the open case (spiders with legs of length at most 3) is
  conjectured NP-complete by its authors.
- Swish (FUN 2026): fully classified. Jelly-No / Hanano (arXiv:2501.12282): open questions are
  about NP vs PSPACE and bounded board height; no reason to expect P.
- Papers read that list no usable open problem: Sumplete, Permutation Match Puzzles, Parks,
  Tatamibari, Yin-Yang, Double Choco, Nondango, Evolomino, Wataridori, Hotaru Beam, Ice Walk,
  T-metacell framework, ASP-completeness of grid Hamiltonicity, Minesweeper variants (FUN 2024),
  Hamiltonian paths in NP-complete puzzles (FUN 2024), Dynasty puzzles (FUN 2026), Zeiger.
- LinkedIn games (Queens, Tango, Zip): no complexity paper with an open problem found by search.

## Coverage and limits

- Searched: arXiv API (pencil puzzle / Nikoli / puzzle + NP-complete, 2020-2026), DROPS listings of
  FUN 2024 and FUN 2026, Semantic Scholar citations, about ten web searches.
- Not covered: IEICE / JIP / Japanese-language puzzle papers (Iwamoto and others), CCCG, JCDCG^3
  proceedings other than what is on arXiv, Simon Tatham's puzzle collection as a list.
- Honest overall finding: recent pencil-puzzle papers almost never leave a "probably easy" case
  open. The three well-supported candidates come from games (chess puzzle, mobile game, video game).
