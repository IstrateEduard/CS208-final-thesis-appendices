# Sweep: FUN 2024, FUN 2022 and other 2022-2026 venues

Date: 19 November 2026. Aim: open problems that might be provable to be in P.

How to read this file
- "Source says" = taken from the paper. Quotes are verbatim from the PDF text (or TeX source)
  that was downloaded and read locally; chess/Tetris piece pictures do not survive text
  extraction and are written in [brackets].
- "Own judgement" = my reasoning, not in the source, not peer-checked.
- "Sanity test" = a quick program run today. Not a proof. The scripts sit in the temporary
  scratchpad (path at the end), not in the project, so they are not saved evidence yet.

Sources opened: 26 (2 DROPS volume pages, 12 FUN papers, 10 arXiv papers, 1 TCS journal PDF,
1 author-hosted full version), plus arXiv listing queries, 5 web searches and Semantic Scholar
"cited by" look-ups.

## Ranked candidates

| # | Problem | Source (year) | Authors' stance | P plausible (1-5) | Doable in 2.5 weeks (1-5) |
|---|---|---|---|---|---|
| 1 | {1,4}-in-8 SAT-E2 (graph orientation, no constants) | arXiv:2603.03488 (2026) | "we do not know" | 4 | 4 |
| 2 | Solo Chess, unlimited captures: rooks plus one uncapturable pawn or king | arXiv:2302.01405 (2023) | "we suspect ... polynomial time" | 4 | 3 |
| 3 | Constrained coloured token swapping, complete bipartite swap graph | arXiv:2601.09681 (2026) | "we believe ... polynomial time" | 4 | 2 |
| 4 | Tetris clearing with only O (2x2) pieces | arXiv:2603.09958 (2026) | "plausibly in P" | 3 | 2 |
| 5 | Solo Chess with pawns only, capture budget 3 or more | FUN 2022, restated TCS 2025 | neutral, leaning hard | 2 | 3 |

### 1. {1,4}-in-8 SAT-E2 (Graph Orientation with {1,4}-in-8 and {0,2}-in-2)

Rules. A multigraph (loops and parallel edges allowed) in which every vertex has degree 8.
Every edge is marked "ordinary" or "same". Choose a state for each edge: an ordinary edge
points into exactly one of its two ends; a "same" edge points into both ends or into neither.
Question: can every vertex receive exactly 1 or exactly 4 incoming half-edges? (In the paper a
"same" edge is an edge subdivided by a {0,2}-in-2 vertex. As a formula: every variable occurs
exactly twice, negations allowed, every clause has 8 literals and needs exactly 1 or exactly 4
true literals.)

Caveat on the statement. The paper's bracket calls this "equivalent to {1,4}-in-8 SAT-E2", and
the paper's SAT convention is positive literals only. Own observation: the positive-only
version (all edges "same") is always satisfiable, because every 8-regular multigraph has a
4-regular spanning subgraph (Petersen's 2-factor theorem, cited from memory). The version with
ordinary edges, which is what "Graph Orientation with {1,4}-in-8 and {0,2}-in-2" literally
allows, is not trivial: unsatisfiable instances exist (see sanity tests). The project should
state the problem in the graph orientation form and say so explicitly.

Source says. MIT Hardness Group, Abel, Demaine, Diomidova, Li, Zhou, "Planar Graph Orientation
Frameworks, Applied to KPlumber and Polyomino Tiling", arXiv:2603.03488v1, 3 March 2026, end
of Section 3.3: "Unfortunately, there are still some cases where we cannot simulate any
terminator, and the problem remains open. For example, we do not know whether Graph Orientation
with {1, 4}-in-8 and {0, 2}-in-2 (which is equivalent to {1, 4}-in-8 SAT-E2) is in P or
NP-hard." They add that a full dichotomy without constants is something "which we do not have".

Own judgement: why it may be polynomial.
- With a fixed target (which vertices get 1, which get 4) the problem is an exact-degree
  subgraph problem (subdivide each ordinary edge by a vertex of required degree 1), which is
  polynomial by matching. The only difficulty is choosing which vertices get 1.
- Parity. Summing in-degrees shows: number of vertices with in-degree 1 = number of ordinary
  edges (mod 2), in each connected component.
- Even case, proved in a few lines (my proof, not checked by anyone): if a component has an
  even number of ordinary edges, walk an Euler circuit and alternate in/out at every passage
  through a vertex; the state flips across a "same" edge and is kept across an ordinary edge,
  so the walk closes up consistently exactly when the number of "same" edges is even, which
  (4n edges in total) is the even case. Every vertex then has in-degree 4. So the answer is
  always YES in the even case.
- Odd case, conjecture: if any solution exists, one exists with exactly ONE vertex of
  in-degree 1. That would give the algorithm "try each vertex, run one matching each".
  Proof idea (sketch only): pair in/out half-edges at every vertex; each in-degree-1 vertex
  keeps 6 unpaired "out" ends, so the edges split into closed trails and open trails joining
  those ends; flipping a set of open trails that forms a cubic sub-multigraph on the deficient
  vertices repairs them. Existence of cubic subgraphs in regular multigraphs is studied
  (Alon-Friedland-Kalai; cited from memory, to be verified), loops need a re-pairing argument.
- Why the authors' gadget method fails here is itself a good sign: trail flips mean no gadget
  can force an edge, so the usual hardness route is closed.

Sanity tests (today). Exhaustive search, n <= 6, about 13,000 random connected instances; a SAT
encoding cross-checked against exhaustive search on 1,500 instances (0 disagreements), then
about 1,400 random instances with 6-14 vertices and about 23,000 structured hub-and-pendant
instances. Results: even case always satisfiable (as proved); odd case sometimes unsatisfiable
(smallest: one vertex with three ordinary loops and one "same" loop); whenever the odd case was
satisfiable, one in-degree-1 vertex was enough. No counterexample to the conjecture.

Red flags. The sets {1,4} have a gap of 2, and "general factor" problems with gaps of 2 are
NP-hard in general (Cornuejols 1988; cited from memory, to be verified), so polynomiality
here must come from the special shape
(degree 8, target 4 = half). The conjecture is supported only by small cases. It is a
constraint problem, not a named puzzle. A positive answer settles one example case; the wider
family (sets S containing j/2) would be the natural extension.

Still open? Paper is from March 2026. Semantic Scholar lists one citing paper (the Tetris paper
below), which does not address it. Web search for the problem name found nothing else.

### 2. Solo Chess with unlimited captures: {pawn^1, rook} and {king^1, rook}

Rules. An n x n board with rooks and one "hero" (a pawn, or a king). Every move is a capture
by normal chess movement (same-colour pieces capture each other); a piece may capture any
number of times. The hero can never be captured. Question: is there a sequence of captures
leaving only the hero?

Source says. Brunner, Chung, Coulombe, Demaine, Gomez, Lynch, "Complexity of Solo Chess with
Unlimited Moves", arXiv:2302.01405 (2023; full version of the JCDCGGG 2022 paper), Section 4:
"Our results in Table 1 leave open the complexity of two cases: {[king]^1, [rook]} and
{[pawn]^1, [rook]}. We suspect that both of these problems can be solved in polynomial time,
essentially because a king or pawn cannot slip by a rook, but it remains to generalize the
algorithm in Section 2.3." (Piece names recovered from the TeX source: \oneking,\rook and
\onepawn,\rook.) The same table has {pawn^1, queen}, {pawn^1, bishop}, {king^1, queen} in P
and {king^1, bishop}, {king^1, knight}, {king^1, pawn}, {pawn^1, knight} NP-complete.

Own judgement. The set of occupied squares shrinks by one per move and squares are never
re-entered, so a solution is a tree: a hero path through rook squares, with every other rook
funnelled into a path square before the hero reaches it. Rooks with unlimited moves can
collapse any row/column-connected group onto one square; the only obstacle is the hero
blocking one row and one column link at a time. The pawn hero looks easier than the king: its
path only goes up, so it has at most n steps and a dynamic programme over its position is
conceivable. The authors' own algorithm (search over "interesting hero paths") needs hero
moves to be a subset of villain moves, which fails only because of diagonal steps.

Red flags. The hero must visit squares in sequence, which is Hamiltonian-path-like; the
neighbouring cases {king^1, bishop} and {king^1, knight} are NP-complete in the same paper.
The existing proof for the easy pairs is long and delicate. Open since 2023 without progress
by a strong group.

Still open? Yes as far as I can find. The author-hosted full version states the same open
problems. Papers citing it (Semantic Scholar): Bilo et al., TCS 2025; Kuhn and Yi, FUN 2026 /
arXiv:2603.01675; neither treats unlimited captures with a hero.

### 3. Constrained Coloured Token Swapping with a complete bipartite swap graph

Rules. A connected graph with one coloured token per vertex; tokens of one colour are
identical. A second small "swap graph" on the colours says which colours may trade places.
A move swaps two tokens on adjacent vertices if their colours are adjacent in the swap graph.
Question: can a given start arrangement be turned into a given target arrangement? Open case:
the swap graph is complete bipartite (colours split into two camps; a swap is legal exactly
when the two tokens are from different camps). Smallest unsolved case: 4 colours, 2 per camp.

Source says. Bilo, Leucci, Martinelli, "Complexity Thresholds for the Constrained Colored
Token Swapping Problem", arXiv:2601.09681 (January 2026), Conclusions: "This leaves open the
problem of characterizing the computational complexity of CCTS when the swap graph is P4-free.
A promising first step in this direction could be studying complete bipartite swap graphs, for
which we believe the problem to be solvable in polynomial time." They prove: PSPACE-hard when
the swap graph contains an induced 4-vertex path; polynomial when it is a star (this extends
the Kornhauser-Miller-Spirakis pebble-motion theorem).

Own judgement. Each camp serves as the "blank squares" for the other, so this is a two-sided
15-puzzle; the 15-puzzle on graphs has a parity-and-connectivity characterisation, and the
paper points to the "friends and strangers" literature (all tokens distinct) for structural
results; whether that literature already covers complete bipartite swap graphs was not checked. A characterisation along the same lines is likely, but the case analysis
(paths, cycles, cut vertices, bipartite base graphs, parity) is long.

Red flags. Reconfiguration problems are often PSPACE-complete, and the same paper shows the
jump happens already at 4 colours with a path swap graph. A full proof probably needs the
whole pebble-motion machinery; a restricted version (for example base graph 2-connected, or
4 colours) is more realistic for 2.5 weeks.

Still open? No citing papers listed yet; web search found nothing newer.

### 4. Tetris clearing with only O pieces

Rules. A board of given width and height with some cells filled, and a number n of 2x2 square
pieces. Each piece is steered left, right and down (it may slide under overhangs), then locks;
full rows vanish and everything above drops one row. Question: can the whole board be cleared
with the n pieces? The O piece does not rotate, so no rotation system is needed.

Source says. MIT Hardness Group, Brunner, Demaine, Hendrickson, Li, "Tetris is Hard with Just
One Piece Type", arXiv:2603.09958 (March 2026; FUN 2026), Section 10: "For clearing, while [O]
pieces cannot rotate, thus simplifying the problem (as there are no spins involving [O] pieces)
and leading us to believe that this is plausibly in P, it is still not straightforward to prove
due to the row-clearing mechanic." The paper proves NP-hardness for every other tetromino
(disproving the old conjecture that I-only Tetris is easy) and gives polynomial algorithms for
dominoes in a simple rotation model. Also left open there: surviving with unrotatable dominoes,
and dominoes under other rotation models.

Own judgement. Without row clearing a region has at most one tiling by 2x2 squares (greedy), so
the whole difficulty is which rows get paired after earlier rows vanish, plus reachability
under overhangs. That may be a small dynamic programme, or it may hide a partition problem.

Red flags. The authors, who know the game best, could not prove it. They report evidence that
the survival version is NP-hard (2x2 packing in orthogonally convex polygons is NP-hard). The
same group's belief about I pieces was wrong for 23 years. A solver needs a faithful Tetris
movement model.

Still open? Yes as far as I can find: only one citing paper (on the game Hive).

### 5. Solo Chess with pawns only and capture budget 3 or more

Rules. White pawns on a board; a pawn captures one step diagonally upward; every move is a
capture; each pawn may capture at most b times. Question: can the board be reduced to one pawn?

Source says. Aravind, Misra, Mittal, "Chess Is Hard Even for a Single Player", FUN 2022
(LIPIcs 226, 5:1-5:20), Concluding Remarks, open problem 2: "What is the complexity of
Generalized Solo Chess played by pawns only, when the pawns are allowed at most a designated
number of captures? Recall that if all pawns can capture at most twice, we have an efficient
characterization (Theorem 4)." Restated in Bilo, Di Donato, Guala, Leucci, TCS 1056 (2025)
115544, Conclusions: "it would be interesting to understand whether Solo-Chess(p, {b}) is
NP-hard for a sufficiently large constant value of b."

Own judgement (derived today, unchecked). Squares are never re-entered, so each occupied
square points to the upper-diagonal square its last occupant captures into: a tree rooted at
the unique top pawn. Only pawns on leaf squares ever move. The instance is solvable exactly
when each square can choose a parent among its (at most two) occupied upper neighbours so that
every non-root square has a leaf of the tree within b-1 steps below it. For b = 2 this is very
rigid (the paper's linear-time result); for large b it is always possible. For b = 3 it is a
two-dimensional local constraint problem on an arbitrary set of squares.

Red flags. Local constraints on arbitrary grid regions are usually NP-hard (tromino tiling
is), the same paper shows the graph version hard on DAGs, and the TCS authors phrase the
question as "is it NP-hard". I rate P as unlikely for general b; either answer for b = 3 would
settle a question posed twice in print.

Still open? Yes as far as I can find. The four papers citing the FUN 2022 paper do not
resolve it; Kuhn and Yi (2026) finish the budget-2 classification only.

## Looked at and rejected

- Swish with two symbols per card (Dailly, Lafourcade, Marcadet, FUN 2024: "This leaves only
  the case of two symbols per card open."). RESOLVED: NP-complete, Horiyama et al.,
  arXiv:2601.09289, FUN 2026 (found by web search; not opened).
- Tetris with a single piece type (open problem of FUN 2024 "Tetris with Few Piece Types").
  RESOLVED NP-hard for all tetrominoes except O by arXiv:2603.09958 (see candidate 4).
- Coloured token swapping on complete bipartite graphs: NP-hard (FUN 2024, Bilo et al.).
- KPlumber last open case: solved, polynomial (arXiv:2603.03488).
- Matching Match puzzle (FUN 2024): authors conjecture NP-complete for spiders with legs of
  length 3; two 2026 follow-ups (arXiv:2609.14113, 2609.26006) prove hardness results.
- Slant without the cycle constraint (Lynch, Spalding-Jamieson, arXiv:2502.13536: "It would be
  very interesting to know, for example, if the problem is still hard without the cycle
  constraint"). Own judgement: equivalent to prescribing sums of some 2x2 windows of a 0/1
  matrix, and negation wires, fan-out and 1-in-3 clauses seem buildable, so probably NP-hard.
  Unverified sketch. Not a P candidate, but a possible hardness side result.
- Pushing Blocks by Sweeping Lines (FUN 2022), Open Problem 1: posed as "Is it NP-complete";
  no reason to expect P.
- Hexasort (arXiv:2603.01244), Jelly-No/Hanano (arXiv:2501.12282): open cases are bounded-
  parameter questions with partition-style hardness nearby.
- Sorting Balls and Water (FUN 2022): open questions are about how many empty bins suffice,
  not about complexity.
- No usable open problem in: FUN 2024 papers 9, 18; FUN 2022 papers 6, 12;
  arXiv:2210.02835; arXiv:2609.26006.

## Gaps

DBLP and OpenAlex were blocked or rate-limited, so venue tables of contents for CCCG, JCDCGGG,
MFCS, ISAAC, STACS and WALCOM were not walked through; those venues were covered only through
arXiv keyword listings (about 110 titles, mostly 2022-2026). Reconfiguration papers at WALCOM/ISAAC
were not searched systematically.

## Scripts for the sanity tests (temporary location)

/private/tmp/claude-501/-Users-eduardistrate-Documents-coding-in-plain-english-final-project/e813d438-7f1d-4298-8c02-81e046176b3d/scratchpad/scripts/sweep_older/
go148.py and go148b.py (exhaustive search), go148sat.py (SAT, needs python-sat), go148x.py
(cross-check), go148star.py (structured family). Downloaded papers and extracted text are in
the sibling folder dl/sweep_older/.
