# Sweep of FUN 2026 (LIPIcs vol. 366) for open problems that may be solvable in polynomial time

Date of sweep: 19 November 2026.
Volume: https://drops.dagstuhl.de/entities/volume/LIPIcs-volume-366 (41 entries, 40 papers).

## Method

- Read the table of contents. Downloaded the 28 papers about puzzles, games or playful decision problems as PDFs
  from DROPS (pattern `https://drops.dagstuhl.de/storage/00lipics/lipics-vol366-fun2026/LIPIcs.FUN.2026.N/LIPIcs.FUN.2026.N.pdf`)
  and extracted the text locally. Read every abstract and every conclusion / open-problems section, and searched
  each text for "open", "conjecture", "unknown", "we believe", "future work".
- Quotes below are verbatim from the extracted PDF text (line breaks and end-of-line hyphens removed).
  Where the paper prints a small picture of a Tetris piece inside a sentence, the picture is written as [O];
  this was confirmed against the arXiv HTML, where the picture file is `pieces_O.svg`.
- Follow-up check: arXiv record of each source (all still v1 except the Mastermind paper, v2 = typo fixes), an arXiv
  title search sorted by date (Tetris, Hexasort, cryptarithm, arithmetical restoration), OpenAlex "cited by" for the
  five source papers, and two web searches. Nothing found that resolves any question below.
- Skipped on purpose: paper 2 (New York Times games, already covered by this project).
- Not read beyond the title: papers 9, 14, 15, 18, 22, 23, 28, 31, 33, 35, 36 (no complexity question in the title:
  mazes technique, coupon collector, quantum language, paper sizes, Gray codes, search trees, Rubik bound,
  zero-knowledge protocols, GNU find).

"Source says" and "my judgement" are kept apart in every entry.

## Ranked candidates

### 1. Level-k "bookworm" addition puzzles for k of 3 or more (paper 12)

- Source: Chapman, Chung, Demaine, Irino, Hendrickson, Kamata, Uehara. "A Bookworm Climbs up the Polynomial
  Hierarchy: Meta-Restoration Complexity in Arithmetic Puzzles". FUN 2026, LIPIcs 366, 12:1-12:15.
  https://drops.dagstuhl.de/storage/00lipics/lipics-vol366-fun2026/LIPIcs.FUN.2026.12/LIPIcs.FUN.2026.12.pdf
- Rules: a written addition of two m-digit numbers in base n, with their sum. Every cell is a fixed digit (type 0)
  or a blank of type 1..k. Level-k question: can the type-k blanks be filled so that there is exactly one way to
  fill the type-(k-1) blanks so that there is exactly one way to fill the type-(k-2) blanks ... so that there is
  exactly one way to fill the type-1 blanks making the sum correct? (Formally: EXISTS v_k, EXISTS! v_(k-1), ...,
  EXISTS! v_1.)
- Source says (verbatim, Section 7, item 3): "While we have shown that level-2 additive restorations admit a
  polynomial-time algorithm, the computational complexity of level-k additive or subtractive restorations for
  k> 2 remains open. Do such problems climb higher in the polynomial hierarchy, or can they still be solved efficiently?"
- Source also proves: the multiplication version is complete for the k-th level of the polynomial hierarchy;
  level 1 and level 2 with addition are in P (column-by-column carry graph).
- My judgement (not from the source): very likely polynomial for every fixed k. Columns interact only through a
  carry bit. The number of ways to fill type-1 blanks is an entry of a product of 2x2 count matrices; "exactly one"
  only needs counts capped at 2, which gives a finite automaton with at most 9 states reading the columns. Counting
  the type-2 fillings accepted by that automaton, again capped at 2, gives another finite automaton, and so on:
  a tower of constant size for fixed k, then a reachability check for the outermost EXISTS.
- Quick sanity test run today (not a proof, not saved as project evidence): this capped-counter DP agreed with brute
  force on 4,900 random small instances (k = 2, 3, 4; base 2 and 3; 3 or 4 columns), 0 mismatches. Script:
  /private/tmp/claude-501/-Users-eduardistrate-Documents-coding-in-plain-english-final-project/e813d438-7f1d-4298-8c02-81e046176b3d/scratchpad/fun2026_sanity/levelk_addition_sanity.py
- Side observation to verify (my reading, not a claim of the source): the level-2 algorithm as printed checks
  uniqueness inside each column for a fixed carry-in and carry-out, then asks for a path in the carry graph. That
  does not rule out a second solution along a different carry sequence. Example: units column "blank + blank = 0",
  next column "0 + 0 = blank", base 10, has 10 solutions, but the printed test finds a path. The capped-counter DP
  handles this case correctly. The full or journal version may already fix it.
- Red flags: the result may be judged small (the argument is short). The running time is a tower in k, so "k part of
  the input" stays open. The base n is treated as a small number (the paper also spends O(n) per column). The DP uses
  that there are only two addends (carry 0 or 1); many addends would need a new idea. No arXiv version was found, so a
  journal version could settle it first.
- Scores: plausibly polynomial 5/5, feasible in 2.5 weeks 5/5, brute force easy, still open: medium confidence.

### 2. Tetris clearing with only O (2x2 square) pieces (paper 32)

- Source: MIT Hardness Group, Brunner, Demaine, Hendrickson, Li. "Tetris Is Hard with Just One Piece Type".
  FUN 2026, LIPIcs 366, 32:1-32:22. Full version arXiv:2603.09958 (v1, 10 March 2026).
  https://drops.dagstuhl.de/storage/00lipics/lipics-vol366-fun2026/LIPIcs.FUN.2026.32/LIPIcs.FUN.2026.32.pdf
- Rules: a board with some filled cells and a supply of 2x2 square pieces. Each piece enters at the top, can be
  moved left, right and down, and locks when it rests on something. A completely filled row disappears and
  everything above moves down one row. Question: can the board be emptied completely?
- Source says (verbatim, Section 10): "For clearing, while [O] pieces cannot rotate, thus simplifying the problem
  (as there are no spins involving [O] pieces) and leading us to believe that this is plausibly in P, it is still
  not straightforward to prove due to the row-clearing mechanic."
- Source also proves: clearing and survival are NP-hard for each of the other six tetrominoes alone (with the SRS
  rotation rules); polynomial algorithms for dominoes and for 1 x k pieces when the top k-1 rows are empty.
- My judgement: plausible. Square pieces cannot rotate, so the "kick" tricks used in all six hardness proofs do not
  exist. Each row's empty runs must have even length and are then tiled by horizontal 1x2 halves in exactly one way;
  the puzzle becomes pairing up halves in rows that are adjacent at the moment of placement, which has a nested
  (bracket-like) structure per column pair. That may give a dynamic programme, or may hide a scheduling problem.
- Red flags: the same paper disproves a 23-year-old conjecture that the I-piece case is polynomial, and its authors
  expect the O-piece survival version to be NP-hard (2x2 square packing). The authors, who are the leading group on
  this topic, say it is "not straightforward". Row clearing changes which rows are adjacent, and pieces must be
  reachable and supported. Exact conventions (given number of pieces versus any number) must be fixed.
- Scores: plausibly polynomial 3/5, feasible 2/5, brute force medium (board search on small boards), still open:
  high confidence (arXiv still v1; the one citing paper on OpenAlex is about the game Hive).

### 3. Nemesis escape game on trees with multiple edges, and on multigraphs of maximum degree 3 (paper 7)

- Source: Berge, Dailly, Gerard. "Nemesis, an Escape Game in Graphs". FUN 2026, LIPIcs 366, 7:1-7:22.
  Full version arXiv:2601.13841 (v1).
  https://drops.dagstuhl.de/storage/00lipics/lipics-vol366-fun2026/LIPIcs.FUN.2026.7/LIPIcs.FUN.2026.7.pdf
- Rules: a graph, some exit vertices, a start vertex. Each round the fugitive moves along one edge, then the Nemesis
  deletes one edge anywhere. In a multigraph an edge with multiplicity r needs r deletions. The fugitive wins on
  reaching an exit; the Nemesis wins when no exit is reachable.
- Source says (verbatim text of Table 1, a table and not a sentence): "Trees ∆ ≤ 3 Planar graphs Arbitrary graphs
  Simple graphs Linear (Th. 1) Linear (Th. 1) ? PSPACE-complete (Th. 3 + Th. 7) Multi- graphs ? ? NP-hard (Th. 2)
  PSPACE-complete (Th. 3)". The prose only says "many open questions remain" and names planar graphs. So the two
  multigraph cells are marked unknown but are not discussed.
- My judgement: the tree case looks easy. Bottom-up rule: need(exit) = infinity, need(v) = max(0, sum over children c
  of min(multiplicity(v,c), need(c)) - 1); the fugitive wins iff some neighbour of the start is an exit or has
  need > 0. Quick sanity test today (not a proof): this rule agreed with exhaustive game search on 5,417 random
  small trees with multiplicities 1 to 3, 0 mismatches. Script:
  /private/tmp/claude-501/-Users-eduardistrate-Documents-coding-in-plain-english-final-project/e813d438-7f1d-4298-8c02-81e046176b3d/scratchpad/fun2026_sanity/nemesis_multitree_sanity.py
- Red flags: the tree result is probably a one-page lemma and may simply not have been written down by the authors;
  on its own it is thin. The maximum-degree-3 multigraph case is unclear: if heavy ("unbreakable") edges are allowed
  it may be as hard as the general game (PSPACE-complete), and the paper does not say how degree is counted. The
  planar questions the authors do name look hard (NP-hard already on planar multigraphs), so they are not proposed.
- Scores: plausibly polynomial 4/5 (5 for trees, 2 for degree 3), feasible 4/5, brute force easy, still open: medium.

### 4. Hexasort with a constant elimination threshold (paper 26)

- Source: Klocker, Fink. "Hexasort - the Complexity of Stacking Colors on Graphs". FUN 2026, LIPIcs 366, 26:1-26:12.
  arXiv:2603.01244 (v1).
  https://drops.dagstuhl.de/storage/00lipics/lipics-vol366-fun2026/LIPIcs.FUN.2026.26/LIPIcs.FUN.2026.26.pdf
- Rules: a graph, a threshold t, and a sequence of stacks, each with a colour and a height. Stacks are placed one by
  one on empty vertices. When a stack is placed, all neighbouring stacks of the same colour move onto it; if the
  total height reaches t the stack vanishes. "Fitting": can all stacks be placed? "Empty": can all be placed so that
  the graph is empty at the end?
- Source says (verbatim, Section 4): "We leave the complexity of the case where t is bounded by a constant as open
  question." (Fitting version) and "We leave as an open question whether Empty Hexasort becomes tractable when
  bounding both the threshold and the number of colors, e.g. by using Lemma 14 as we did for the Fitting case."
- Source also proves: Empty is weakly NP-hard with one colour on two disjoint edges, strongly NP-hard on trees of
  bounded height or degree; Fitting is fixed-parameter tractable in (colours, threshold); both are polynomial on
  constant-size graphs when t is polynomially bounded.
- My judgement: the Empty question with constant colours and threshold is the better half. The authors sketch a
  route (large graphs contain many disjoint small "spiders" and are then trivially solvable; what is left has
  simple structure). With constant t and constant colours all hardness sources in the paper (Partition and
  3-Partition numbers) disappear. The Fitting question with unbounded colours looks more like packing.
- Red flags: Empty is hard under several other severe restrictions; the remaining graphs (long paths, cycles, stars
  with a tail, plus a bounded number of extra vertices) need a real case analysis; the authors call the structural
  step "the main challenge".
- Scores: plausibly polynomial 3/5, feasible 2/5, brute force easy, still open: high confidence.

### 5. Tetris with rotatable dominoes under a different rotation model (paper 32)

- Same source as candidate 2.
- Source says (verbatim, Section 10): "For rotatable dominoes, one problem that remains open is whether Tetris
  clearing and survival remain solvable in polynomial time if we assume a different rotation model, such as a
  version of SRS for dominoes." They add that adapting their algorithm is "much more tricky, and it is also possible
  that the problem is NP-hard."
- Source also proves: with their "falling" rotation model (a rotation never moves the piece up) survival and
  eventual clearing with dominoes are polynomial (reachability plus a two-column dynamic programme). The paper also
  notes that surviving a sequence of unrotatable dominoes is the one question left open from the 2017 paper
  "Total Tetris"; that older paper was not opened in this sweep.
- My judgement: a polynomial algorithm already exists for one rotation model, so the same proof skeleton may carry
  over if the new model only enlarges the set of reachable placements.
- Red flags: the problem is not fully specified (no official rotation system for dominoes; one must be chosen and
  justified); upward kicks are exactly what made the single-tetromino cases NP-hard in the same paper.
- Scores: plausibly polynomial 3/5, feasible 2/5, brute force medium, still open: high confidence.

### 6. Swish: does any swish exist when cards may be flipped or rotated? (paper 25)

- Source: Horiyama, Ito, and co-authors. "Computational Complexity of Swish Is Solved". FUN 2026, LIPIcs 366,
  25:1-25:12.
  https://drops.dagstuhl.de/storage/00lipics/lipics-vol366-fun2026/LIPIcs.FUN.2026.25/LIPIcs.FUN.2026.25.pdf
- Rules: each card has one hoop and one ball at points of an h x w grid. A set of cards is a swish if, after
  optionally flipping or rotating cards, every grid point carries either nothing or exactly one hoop and one ball.
- Source says (verbatim, Section 4, with one sentence omitted): "The other is the complexity of finding a swish
  (allowing flip and/or rotation) of any size or of size at least (or at most) k for a small integer k, e.g., k = 3.
  [...] The other two types are basically open, but we will also remark partial observations in the journal version."
- Source also proves: finding a swish of size at least k (k in the input) is NP-complete as soon as one flip or the
  180-degree rotation is allowed, and polynomial (bipartite matching) when neither is allowed.
- My judgement: "any size" asks for one directed cycle in a mirror-symmetric graph that uses each card once. Without
  flips it is plain cycle detection. The symmetry might give a clean characterisation.
- Red flags: this is a "cycle avoiding forbidden pairs" problem, which is NP-hard in general graphs; the authors
  announce partial observations in a journal version, so it may be settled soon; the statement is loosely worded.
- Scores: plausibly polynomial 2/5, feasible 2/5, brute force easy, still open: medium confidence.

## Open questions found but not proposed

- Paper 39 (Permutation Mastermind): consistency checking with 2-local guesses has a randomized polynomial
  algorithm. The paper does not pose a deterministic algorithm as an open problem, and the reduction goes through
  exact-weight perfect matching, whose derandomization is a famous 40-year-old open problem. Not a realistic target.
- Paper 37 (Stickers): "Is Flat Cover(P, ~E, Q) NP-complete?" for stains of height 1. Explicit, but it is a packing
  question with no sign of being easy.
- Paper 7 (Nemesis): planar graphs, with or without a fixed number of exits. Explicitly open, authors call it
  "a challenging question"; NP-hard already on planar multigraphs.
- Paper 4 (Closed hull / interval games): authors conjecture hardness.
- Paper 29 (Kuru Kuru Kururin): authors conjecture weak co-NP-hardness of the remaining base case.
- Paper 24 (Happy vertex game): open whether the caterpillar case is in NP or PSPACE-complete; existence of a
  polynomial kernel. No "probably easy" question.
- Paper 5 (Token positional games): asks for a characterisation of when Maker wins with Breaker holding two tokens;
  with both token counts constant it is already polynomial (XP algorithm), so there is no clean open P question.
- Paper 20 (Permutation match puzzles): only vague directions ("identify tractable special cases").
- Paper 8 (Directed grabbing game): asks for faster algorithms (already polynomial for a fixed number of paths).
- Paper 12, other items: other quantifier types; parsimonious reductions. Not complexity-of-a-puzzle questions.
- Paper 19 (ARRIVAL): "whether it can be solved in polynomial time remains a major open question". Far too hard.
- Papers 3, 6, 13, 16, 17, 21, 27, 30, 38, 40: no open decision-complexity question stated (27 and 25 advertise
  complete classifications; 6 gives no complexity question; 17 asks about running time of sorting strategies).

## Recommendation

Candidate 1 is the only one that is both explicitly open and close to certain to work in the time available; its
weakness is that it may be too easy to carry a thesis alone. Candidate 2 is the most prestigious but risky.
Candidate 3 (tree case) is a cheap extra result. Candidates 4 to 6 are real but uncertain.
