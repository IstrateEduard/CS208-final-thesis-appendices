# Sweep: arXiv keyword search (Jan 2024 - 19 Nov 2026) for open problems that might be polynomial

Status: complete (19 Nov 2026).

## Method

- arXiv API (export.arxiv.org), 17 keyword queries over abstracts and titles: puzzle / game / solitaire /
  reconfiguration / token / tiling combined with "remains open", "left open", "open problem", "we conjecture",
  "we believe", polynomial, NP-complete, PSPACE-complete; categories cs.CC, cs.DS, cs.DM, cs.CG, math.CO, cs.GT.
  About 900 distinct papers listed by title, about 60 abstracts read.
- 24 papers opened in full (PDF downloaded from arxiv.org/pdf/<id>, text extracted locally, searched for
  open-problem sentences). All quotes below are verbatim from that extracted text, with line-break hyphens
  rejoined. Where a symbol did not survive extraction it is shown in [square brackets].
- "Already solved?" checks: arXiv searches by problem name for later papers, plus three web searches.
- Limits: arXiv abstracts rarely mention the open cases, and arXiv has no full-text search, so this sweep only
  sees papers whose abstracts matched. Journal-only and conference-only papers are not covered.

Everything under "Source says" is from the paper. Everything under "My judgement" is mine and unproven.

## Candidates, best first

### 1. Constrained Colored Token Swapping with a complete bipartite swap graph

- Source: D. Bilo, S. Leucci, A. Martinelli, "Complexity Thresholds for the Constrained Colored Token Swapping
  Problem", arXiv:2601.09681v1, 14 Jan 2026. https://arxiv.org/pdf/2601.09681
- Rules: a connected graph has one coloured token on every vertex. A second small "swap graph" on the colours
  says which pairs of colours may trade places. A move swaps two tokens on adjacent vertices if their colours are
  adjacent in the swap graph. Question: can a start arrangement be turned into a target arrangement?
- Source says (verbatim): "This leaves open the problem of characterizing the computational complexity of CCTS
  when the swap graph is P4-free. A promising first step in this direction could be studying complete bipartite
  swap graphs, for which we believe the problem to be solvable in polynomial time."
- Known (from the paper): PSPACE-hard when the swap graph has an induced 4-vertex path, even on planar cubic
  graphs; polynomial when the swap graph is a star (so for 3 colours), by extending Kornhauser-Miller-Spirakis
  pebble motion.
- My judgement: smallest open case is 4 colours with swap graph K_{2,2}. Each colour class sees the other class
  as "blanks", so this is two interleaved sliding puzzles; on a path the answer is just "the order of each class
  is preserved". Likely a group-theoretic characterisation in the Wilson / pebble-motion style.
- Red flags: the general proof probably needs a Kornhauser-Miller-Spirakis style case analysis (trees, cycles,
  2-connected graphs), which is long. A realistic 2.5-week target is a restricted theorem (K_{2,2} on trees, or
  on 2-connected graphs).
- Resolved? arXiv search for "colored token swapping" finds no later paper; web search finds none.

### 2. Distance-d colouring reconfiguration on trees (start with d = 2)

- Source: N. Banerjee, C. Engels, D. A. Hoang, "Distance Recoloring", arXiv:2402.12705v5 (v5 dated 16 May 2026,
  accepted to COCOON 2026). https://arxiv.org/pdf/2402.12705
- Rules: a (d,k)-colouring gives each vertex one of k colours so that vertices within distance d differ. A move
  recolours one vertex and must keep a (d,k)-colouring. Question: can colouring A be turned into colouring B?
- Source says (verbatim): "Notably, the complexity of (d, k)-Coloring Reconfiguration (d >= 2) remains unresolved
  even for trees. We have only partially addressed this question by developing a quadratic-time algorithm for
  paths (a subclass of trees)."
- Known (from the paper): PSPACE-complete on planar 2-degenerate graphs and on chordal graphs (even d);
  polynomial on paths and on graphs of diameter at most d.
- My judgement and a quick test (not a proof):
  - For d = 2 on a tree with maximum degree D, colourings exist only for k >= D+1. With k = D+2, brute force found
    the reconfiguration graph connected on all 325 random trees tried (4-8 vertices). This matches a theorem I
    recall (Bonamy et al., chordal graphs with one spare colour) but did not open in this session - verify.
  - So the only real case is k = D+1, where the closed neighbourhood of every maximum-degree vertex is frozen.
  - The naive rule "A and B are reachable iff they agree on those frozen neighbourhoods" held on 550 random trees
    (4-12 vertices) but is FALSE in general: on the 10-vertex "double broom" (path v1-w1-u1-u2-w2-v2 with two
    extra leaves on v1 and on v2, k = 4) two colourings that differ only by swapping u1 and u2 are not reachable.
    So the problem is not trivial, but the obstruction looks local.
- Red flags: list-colouring reconfiguration is PSPACE-complete already at pathwidth 2, and squares of trees have
  pathwidth 2 or more. The authors have had the tree case open through five versions.
- Resolved? No later arXiv paper found; v5 (May 2026) still states it open.

### 3. Matching-Match on spiders with legs of length at most two, arbitrary precolouring

- Sources: I. Dumitru, A. Miclaus, A. Popa, "Colored Interaction-Profile Realization: Complexity of
  Matching-Match on Spiders", arXiv:2609.14113v1, 12 Sep 2026, https://arxiv.org/pdf/2609.14113 ; same authors,
  "Structural Complexity of Matching-Match: Dense and Sparse Graphs", arXiv:2609.26006v1, 22 Sep 2026,
  https://arxiv.org/pdf/2609.26006
- Rules: given a graph, some vertices precoloured, and a multiset of "sticks" (unordered pairs of colours), with
  as many sticks as edges. Colour the remaining vertices so that the multiset of colour pairs on the edges is
  exactly the stick multiset. A spider is a tree with one branching vertex (the body) and paths (legs) attached.
- Source says (verbatim, 2609.14113): "Two main questions remain open. First, is FMMP polynomial-time solvable or
  NP-complete on arbitrarily precolored spiders with legs of length at most two when c is part of the input."
  The later paper repeats it: "For spiders whose legs have length at most two, is FMMP polynomial-time solvable
  or NP-complete under arbitrary precoloring when the number of colors is unrestricted?"
- Known (from the papers): polynomial without precolouring (Iburi-Uehara, FUN 2024); fixed-parameter tractable in
  the number of colours; polynomial for "two broad precoloring regimes"; NP-complete for legs of length exactly
  three with precolouring; W[1]-hard on general spiders with only the body precoloured.
- My judgement: after fixing the body colour b, each leg of length two uses a stick {b,x} and a stick {x,y}. The
  problem becomes: orient every non-b stick (choose which end is the "middle"), respecting the supply of
  {b,x} sticks, and match the oriented sticks to legs whose middle or leaf colour is prescribed. Each piece alone
  is a bipartite matching / flow problem; the open question is whether the combination still is.
- Red flags: the combination has a three-way-assignment flavour (leg, first stick, second stick), which is how
  3-dimensional-matching hardness usually enters. I rate it a coin flip. The same group published three papers on
  this puzzle in September 2026 and may settle it themselves.
- Resolved? arXiv search for "Matching-Match" finds nothing after 22 Sep 2026.

### 4. Tetris clearing with only O (2x2 square) pieces

- Source: MIT Hardness Group, J. Brunner, E. D. Demaine, D. Hendrickson, J. Li, "Tetris is Hard with Just One
  Piece Type", arXiv:2603.09958v1, 10 Mar 2026. https://arxiv.org/pdf/2603.09958
- Rules: a board of fixed width with some filled cells; a given number of 2x2 pieces arrive one at a time, each is
  steered left/right/down from the top and locks when it rests; full rows vanish and rows above drop.
  Question: can the board be completely cleared?
- Source says (verbatim; the piece icon did not extract and is shown as [O]): "For clearing, while [O] pieces
  cannot rotate, thus simplifying the problem (as there are no spins involving [O] pieces) and leading us to
  believe that this is plausibly in P, it is still not straightforward to prove due to the row-clearing
  mechanic." The abstract confirms hardness is proved "for any tetromino piece type P except for O".
- My judgement: a region has at most one tiling by 2x2 squares (the top-left cell forces a square), so without row
  clearing the placement is forced and only the order matters.
- Red flags: the same paper disproves a 23-year-old conjecture that I-pieces-only Tetris is polynomial, which is
  exactly the trap this project has met before. The authors report evidence that the survival version for O
  pieces is NP-hard. Row clearing shifts the board, so the forced-tiling argument does not carry over directly.
  Rules are longer than a paragraph.
- Resolved? arXiv search for Tetris finds no later paper.

### 5. Empty Hexasort with bounded threshold and bounded number of colours

- Source: L. Klocker, S. D. Fink, "Hexasort - The Complexity of Stacking Colors on Graphs", arXiv:2603.01244v1,
  1 Mar 2026. https://arxiv.org/pdf/2603.01244
- Rules: a graph, a threshold t, and a sequence of stacks (colour, height). Each stack is placed on an empty
  vertex; all neighbouring stacks of the same colour merge onto it; if the height reaches t the stack vanishes.
  Empty Hexasort asks whether the whole sequence can be placed so that the graph ends empty.
- Source says (verbatim): "We leave as an open question whether Empty Hexasort becomes tractable when bounding
  both the threshold and the number of colors, e.g. by using Lemma 15 as we did for the Fitting case."
- Known (from the paper): NP-hard with one colour on two disjoint edges (weakly), strongly NP-hard on trees of
  bounded height or degree; the Fitting variant is fixed-parameter tractable in colours plus threshold.
- My judgement: the authors name the method they expect to work and the missing step (a structural lemma), which
  is a mild positive sign. Bounded t and colours means only constantly many stack types.
- Red flags: the missing step is a graph-structure argument, and the algorithm would have large constants. The
  answer may be "polynomial for each fixed bound" rather than a clean algorithm.
- Resolved? arXiv search finds no later paper.

### 6. Flood-It on the 128 unclassified "jewel" graph classes

- Source: M. Darmuentzel, C. Rosenke, M. Scheibner, "Flood-It with Jewelry - Characterizing the Game Complexity
  for Cograph Generalizations", arXiv:2606.23837v1, 22 Jun 2026 (short version at MFCS 2026).
  https://arxiv.org/pdf/2606.23837
- Rules: a vertex-coloured graph; a move picks a colour and recolours the single-coloured component of a pivot
  vertex (fixed pivot, or freely chosen in Free Flood-It). Question: can the graph be made one colour in at most
  k moves?
- Source says (verbatim): "Conjecture 13. Flood-It and Free Flood-It are solvable in polynomial time on all 128
  remaining classes." The classes are "(i) (P5,bull)-free graphs containing a gem or (ii) (bull,chair)-free
  graphs".
- Red flags: the authors also write "We suspect that resolving them will require fundamentally different
  approaches". This is structural graph theory on forbidden-induced-subgraph classes, not a puzzle argument.
  High plausibility, low feasibility in 2.5 weeks.
- Resolved? Not found, but the arXiv keyword check was noisy (the hyphen in "Flood-It" breaks the search).

### 7. Graph orientation / SAT with {1,4}-in-8 clauses, every variable used exactly twice

- Source: MIT Hardness Group, Z. Abel, E. D. Demaine, J. Diomidova, J. Li, Z. Zhou, "Planar Graph Orientation
  Frameworks, Applied to KPlumber and Polyomino Tiling", arXiv:2603.03488v1, 3 Mar 2026.
  https://arxiv.org/pdf/2603.03488
- Rules: orient the edges of a graph whose vertices have degree 8 or 2 so that every degree-8 vertex has exactly
  1 or 4 incoming edges and every degree-2 vertex has 0 or 2.
- Source says (verbatim): "Unfortunately, there are still some cases where we cannot simulate any terminator, and
  the problem remains open. For example, we do not know whether Graph Orientation with {1, 4}-in-8 and
  {0, 2}-in-2 (which is equivalent to {1, 4}-in-8 SAT-E2) is in P or NP-hard."
- My judgement: no stated belief either way. {1,4} has a gap of two missing values, which is the classic
  hardness condition for general-factor problems, so I lean NP-hard. A computer search over small gadgets could
  settle hardness; a polynomial algorithm would need a new idea.

## Looked at and rejected

- Slant (Gokigen Naname) without the cycle rule - arXiv:2502.13536 (Lynch, Spalding-Jamieson, Feb 2025).
  Verbatim: "It would be very interesting to know, for example, if the problem is still hard without the cycle
  constraint". The problem is equivalent to: fill a 0/1 grid so that prescribed 2x2 windows have prescribed sums.
  My sketch (unverified): diagonal chains of free cells joined by sum-1 windows act as wires, and a window with
  three free cells and sum 1 is an exactly-one-of-three clause, so a reduction from planar positive 1-in-3-SAT
  looks routine. Likely NP-complete, so not a polynomial-time candidate (it could be a quick hardness result).
- Tetris clearing with one piece type other than O - open in arXiv:2404.10712 (2024), since proved NP-hard in
  arXiv:2603.09958 (2026).
- Repeated-round pile-shuffle sorting - arXiv:2506.05518: open, but the author conjectures NP-hard.
- Hanano / Jelly-no restricted versions - arXiv:2601.08057: open cases suspected PSPACE-complete.
- Trail Trap - arXiv:2405.05195: authors conjecture PSPACE-complete.
- Simple curved expert nonograms - arXiv:2505.01554: authors suspect NP-hard.
- Swish with two symbols, Connected Components Reconfiguration on chordal graphs, Ungar games, Hunters and
  Rabbit, KPlumber: all resolved in 2026 papers (the first four as hard, KPlumber as polynomial).
- No usable open statement found in: Solo Chess (classification complete), Directed Token Sliding, Permutation
  Match Puzzles, Knight Exchange, Solitaire of Independence, Calisson / lozenge tiling, extended
  independent-set reconfiguration rules, Minesweeper variants.

## Reproducing the quick test in candidate 2

Double broom, vertices 0..9, edges 0-1, 1-2, 2-3, 3-4, 4-5, 0-6, 0-7, 5-8, 5-9, k = 4, distance 2.
Colourings (1,0,2,3,1,0,2,3,2,3) and (1,0,3,2,1,0,2,3,2,3) agree on the closed neighbourhoods of the two
degree-3 vertices but lie in different components (768 colourings, 576 components). The throwaway scripts are in
the session scratchpad and are not saved in the project.
