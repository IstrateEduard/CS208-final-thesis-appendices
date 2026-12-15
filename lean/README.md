# Lean formalization of the Tiles results and of the bookworm algorithm (9 December 2026)

Setup once: `sh setup.sh` (installs Lean via elan into `~/.elan`, downloads Mathlib, ~7 GB in `.lake/`;
exclude `.lake/` from any zip you hand in). Build: `~/.elan/bin/lake build` (two to three minutes the first time).

**Status: the mathematics of `research/tiles/tiles_np_complete.md` is proved in Lean: Theorem 3
as an equivalence for every simple graph, membership in NP, the parameter list of Theorem 1,
Theorem 2 (the characterization) and Proposition 6. From the companion note on sharing number 2
(`research/tiles/tiles_sharing2.md`), the parameters of J(G) (Theorem 4) and Theorem 5 (both
directions) are proved, so the reduction at sharing number 2 is machine-checked too (bundled as
`theorem4_reduction`). The same note's remark on sharing number exactly s (every s ≥ 2) is proved
too. From `research/tiles/tiles_easy_cases.md`, Theorem 7 (tiles with at most two features) and
Theorem 8 (the fewest teleports at sharing number 1, with the note's own formula) are proved in
both directions, and so is the reduction behind Corollary 9. From the paper of Alberti et al.,
Theorem 4 (the game with teleports) and Theorem 24 (sharing number 1) are proved. For the
bookworm note (`research/bookworm/bookworm_in_p.md`), the correctness of both algorithms is
proved for every level k: the algorithm of Section 4 (Theorem A0: Lemmas 1 to 3 and the
outermost quantifier), also for subtraction (Section 4.5), and the algorithm of Section 5.5 that
never tries digits (Theorem A), with Lemmas 4, 5 (also for infinite end points) and 6 (at most 385
pieces, within the note's 469) and the bound on the size of the numbers. Validity with carries
is proved equivalent to the numbers adding up, the true answers on the examples of Section 6 are
checked, and the kernel runs the Section 5.5 algorithm on instances in base 10^18. For a fixed
base the yes-instances of every level form a regular language (Section 7), and the extension of
Section 8 to "exactly c" in place of "exactly one" is proved for every c, and so is the
referee's remedy in Section 8: merging the dead level-1 states changes no answer. Restricted
cells (Section 8, for example "no leading zero") and more addends (Section 8, carries up to
the number of addends minus 1) are proved too, through versions of the Section 4 proofs for
columns of any kind and for any deterministic column-by-column check. For the running time
of Theorem A0 the counting is proved (a step reads only the digits of the levels above, so
small tables suffice), not the time itself. Not in Lean: the cited NP-hardness of Hamiltonian
cycle, and running times.** No `sorry`;
`#print axioms` shows only Lean's three standard axioms (propext, Classical.choice, Quot.sound).

The main statements:

* `solvable_iff_spanningClosedTrail`: for a simple graph G with at least 2 vertices, I(G) is
  solvable without teleports if and only if G has a spanning closed trail.
* `solvable_iff_hamiltonian`: if G also has maximum degree at most 3, I(G) is solvable without
  teleports if and only if G has a Hamiltonian cycle. (Both are bundled as `theorem3_iff`.)
* `solvable_iff_certificate`: a board of n tiles is solvable without teleports if and only if
  the checker `checkPlay` accepts a start tile and at most n(n-1)/2 moves, all among the n tiles.
* `boardI_size`: I(G) has 3n tiles, each using only the features 0, ..., 3n + n² - 1.
* `theorem1_params`: the parameter list of Theorem 1 for cubic G (features on 2 or 4 tiles,
  tiles with 2 or 5 features, sharing number exactly 4, no two tiles equal).
* `solvable_eraseFeat_iff`: Proposition 6 (twin features), for every board.
* `theorem2`: if every feature is on exactly two tiles, a board is solvable without teleports
  iff the graph of tiles that share a feature is connected on the non-empty tiles and has at
  most two vertices of odd degree.
* `theorem4_params`: for a simple graph G with at least one vertex and maximum degree at most 3,
  every feature of J(G) is on 0, 2 or 4 tiles, every tile has at most 7 features, the sharing
  number is exactly 2, and no two tiles are equal.
* `theorem5_onlyIf`: for a simple graph G with at least 2 vertices and maximum degree at most 3,
  if J(G) is solvable without teleports then G has a Hamiltonian cycle.
* `theorem5_if`: for a simple graph G with maximum degree at most 3, if G has a Hamiltonian
  cycle then J(G) is solvable without teleports.
* `theorem5`: Theorem 5 as an equivalence. For a simple graph G with at least 2 vertices and
  maximum degree at most 3, J(G) is solvable without teleports if and only if G has a
  Hamiltonian cycle. (The note assumes at least 3 vertices; Lean needs only 2.)
* `boardJ_size`: J(G) has 15n tiles, each using only the features 0, ..., 27n + n² - 1.
* `theorem4_reduction`: everything Lean proves about the reduction G ↦ J(G) in one statement:
  its size, the parameters of `theorem4_params`, and Theorem 5.
* `theorem7`: if every tile has at most 2 features, a board is solvable without teleports iff
  (a) every tile is empty, or (b) exactly two tiles are non-empty and they are equal, or (c) every
  feature is on an even number of tiles, the number of tiles with exactly one feature (`n1`) is
  0 or 2, the non-empty tiles are connected through shared features, and if `n1 = 0` they are
  not all equal.
* `theorem24`: Theorem 24 of Alberti et al. A board with at least one tile in which any two
  tiles share at most one feature is solvable without teleports iff its structure graph (tiles
  and features as vertices) has an Eulerian trail that starts and ends at tile vertices.
  `share1_iff` says the same in plain terms: every feature on an even number of tiles, the
  non-empty tiles connected, at most two tiles with an odd number of features.
* `theorem4_teleports`: Theorem 4 of Alberti et al. With teleports allowed, a board can be
  cleared iff it can be cleared in a single unbroken combo iff every feature is on an even
  number of tiles. `no_dead_end`: on such a board, after any moves at all and standing on any
  tile, the player can still clear the rest in a single combo.
* `theorem8_groups`, `theorem8_groups_min`: Theorem 8 of `tiles_easy_cases.md`. If any two tiles
  share at most one feature and every feature is on an even number of tiles, the board can be
  cleared with at most k teleports iff N ≤ k + 1, where N is the sum over the groups of
  linked tiles of max(1, odd/2) and odd is the number of tiles of the group with an odd number
  of features; so the fewest teleports is N - 1. (`theorem8` is the same with N written as
  the number of groups without odd tiles plus half the number of odd tiles.)
* `corollary9`, `corollary9_approx`: for J(G), the fewest teleports is 0 iff G has a Hamiltonian
  cycle, and so is any number within a factor c of it.
* `sharing_exactly`: for every s ≥ 2, `boardJs G s` (J(G) with s - 2 copies of one feature) has
  15n tiles, sharing number exactly s, and is solvable without teleports iff G has a
  Hamiltonian cycle.
* `puzzle_iff`, `decideLevel_iff`: the algorithm of Section 4 of `bookworm_in_p.md` (capped
  counting machines, then the set of reachable states) answers the level-k question
  "exists v_k, exactly one v_{k-1}, ..., exactly one v_1 such that the filling is valid"
  correctly, for every k ≥ 1 and every base n ≥ 2. `lemma1`, `lemma2`, `lemma3` are the note's
  Lemmas 1 to 3, `unique_iff` is the uniqueness test, and `card_Q_succ` gives the state counts
  (9, then 3^9, ...).
* `section6_ex1` to `section6_ex3`: on the three examples of Section 6.1 of the note, the level-2
  algorithm printed in the FUN 2026 paper, as the note reads it (`paperAlg`), answers "yes" and
  the true answer is "no". `section6_ex4`, `section6_ex5`: the true answers ("yes") of the two
  examples of Section 6.2. `thesis_ex2`, `thesis_ex4`, `thesis_ex5`: the thesis algorithm of
  Section 6.2, as the note reads it (`thesisAlg`), answers "yes" wrongly on the second example
  and "no" wrongly on the two Section 6.2 examples.
* `subPuzzle_iff`: the same algorithm, on the columns with their rows relabelled
  (x, y, z) to (y, z, x), answers the level-k question for a written subtraction x - y = z with
  borrows (Section 4.5). `valid_iff_val`, `puzzle_valid_iff_val`, `subValid_iff_val`: carries
  (borrows) as in the definitions exist exactly when the numbers spelled by the rows satisfy
  A + B = S (X - Y = Z), so the column-by-column definitions say what they should.
* `decideDF_iff`: the algorithm of Section 5.5 (`decideDF`), which never enumerates the
  fillings of a column, answers the level-k question for every k ≥ 1 and every base n ≥ 2.
  `lemma6_window`: the behaviours change value at no more than 384 integers, all in
  (-2n, 2n] (Lemma 6 with the size of the numbers). `bigBase_ex4`, `bigBase_ex2`,
  `bigBase_level3`: the kernel runs `decideDF` on instances in base 10^18 at levels 2 and 3.
* `yesLang_isRegular`: for a fixed base n and level k ≥ 1, the level-k yes-instances, read as
  words with one letter per column, form a regular language (Mathlib's `Language.IsRegular`);
  the automaton is the Section 4 algorithm (Section 7 of the note, fixed base).
* `puzzleC_iff`: with counters capped at c + 1 and acceptance "the count is c", the Section 4
  algorithm answers the level-k question with "exactly c" in place of "exactly one", for every
  c (Section 8 of the note; the paper's Open Question 1 mentions "exactly two").
  `puzzleC_one`: for c = 1 this is the original question.
* `decideLevelM_eq`: merging the level-1 states in which no counter equals 1 (the remedy the
  round-4 referee tried, Section 8 of the note) changes no answer at any level; the level-1
  machine then has 6 states instead of 9 (`card_live`), the reachable sets never grow
  (`card_reachM_le`), and on a small example one shrinks (`merge_shrinks_ex`).
* `restricted_iff`: with cells that may only take digits from given sets (Section 8 of the
  note), the Section 4 algorithm with local fillings over the allowed digits answers the
  level-k question, for every k ≥ 1. It is an instance of `Model.decideLevel_iff`, Theorem A0
  for columns of any kind with their own local fillings. `restricted_full`: with every digit
  allowed it is the original question. `leading_zero_ex`: "no leading zero" turns a level-2
  "yes" into a "no".
* `addends_iff`: for a + 1 addends, digits below n and every k ≥ 1, the Section 4 algorithm
  with carries 0, ..., a answers the level-k question (validity with carries that are any
  natural numbers; `carry_lt`: no carry exceeds a). It is an instance of
  `Frame.decideLevel_iff`, Theorem A0 for any deterministic check of one column at a time on
  a finite state set. `levelA_two`: two addends give the original question. `three_ex1` to
  `three_ex3`: the kernel runs the algorithm on puzzles with three addends.
* `work_le`: the counting behind the running time of Theorem A0. `step_local`: a step reads
  only the digits of the blanks of the levels above, so a table with `|Q_j| * n^na` entries
  (`card_table`) holds every value needed; with `na + nb ≤ 3` (`na_add_nb`) the table
  operations of one column number at most `k * |Q_{k-1}| * |Q_{k-2}| * n^3`, the note's
  bound. `C_two`, `C_three`: the note's constants. That a program spends one unit of time per
  table operation is not modelled.

| File | What it proves | Status |
|---|---|---|
| `TilesProof/Basic.lean` | The rules: boards, standard moves, plays, "solvable without teleports" | Compiles |
| `TilesProof/Facts.lean` | For every board: no pair of tiles is used twice (Fact 1); at most two tiles have odd degree (first and last tile); a play that clears the board visits every non-empty tile; every feature of a solvable board is on an even number of tiles | Compiles |
| `TilesProof/Construction.lean` | Builds I(G) and the play of Section 6.2; the kernel checks that the play wins on the triangle (15 moves), K4, the cube (40 moves) and the bowtie (a closed trail that is not a Hamiltonian cycle) | Compiles |
| `TilesProof/OnlyIf.lean` | `onlyIf`: if I(G) is solvable, the edges along which the solution crosses between vertices form a connected spanning subgraph of G with all degrees even and at least 2. `onlyIf_maxDegree3`: for maximum degree 3, all those degrees are exactly 2 | Compiles |
| `TilesProof/If.lean` | `ifTrail` / `solvable_of_trail`: if G has a closed trail through every vertex that uses no edge twice, the play of Section 6.2 is a teleport-free play on I(G) that empties the board | Compiles |
| `TilesProof/Theorem3.lean` | `theorem3`, `theorem3_maxDegree3`: both directions side by side. `hamH_of_twoRegular`: a connected spanning subgraph with all degrees 2 is a Hamiltonian cycle. `solvable_iff_hamiltonian`: the equivalence for maximum degree 3 | Compiles |
| `TilesProof/NP.lean` | `Plays.length_le` (a solution has at most n(n-1)/2 moves), `checkPlay_iff` (the checker accepts exactly the winning plays), `solvable_iff_certificate`, `boardI_size` | Compiles |
| `TilesProof/Euler.lean` | `euler`: a connected graph with all degrees even has a closed trail through every vertex (Hierholzer's proof). `solvable_iff_spanningClosedTrail`, `theorem3_iff` | Compiles |
| `TilesProof/Params.lean` | `theorem1_params`: for a cubic G, every feature of I(G) is on exactly 2 or 4 tiles, every tile has 2 or 5 features, the sharing number is exactly 4, and no two tiles are equal (the parameter list of Theorem 1) | Compiles |
| `TilesProof/Twins.lean` | `solvable_eraseFeat_iff` (Proposition 6): removing one of two features that are on exactly the same tiles does not change solvability, for every board | Compiles |
| `TilesProof/Theorem2.lean` | `theorem2` (Theorem 2, every feature on exactly two tiles), with Euler's theorem for open trails (`trail_aux`) | Compiles |
| `TilesProof/BoardJ.lean` | Builds J(G) (15 tiles per vertex, ports numbered by neighbour order) and proves `theorem4_params` | Compiles |
| `TilesProof/OnlyIfJ.lean` | `theorem5_onlyIf`: Lemma 1 (the gadget's partner table, checked by the kernel over all 729 states of the six internal links), Lemma 2 (`s_v` is even) and the "only if" direction of Theorem 5 | Compiles |
| `TilesProof/IfJ.lean` | `theorem5_if`, `theorem5`: the "if" direction of Theorem 5 (Section 4 of the note). The first lap around the Hamiltonian cycle is a valid play, with an exact description of what it removes; the tiles that remain form a connected plan with every degree even, in which each plan edge shares a feature and each feature of a tile is shared with exactly one plan neighbour, so an Euler circuit (`trail_aux` from Theorem 2) clears them. The gadget's local tables (which features stay, the 15-tile local plan, its degrees and connectivity) are checked by the kernel | Compiles |
| `TilesProof/Theorem4.lean` | `boardJ_size`, `theorem4_reduction`: the reduction of Theorem 4 (size, parameters, sharing number exactly 2, correctness) in one statement | Compiles |
| `TilesProof/TwoFeatures.lean` | `theorem7_only_if`, `theorem7_if`, `theorem7` (Theorem 7 of `tiles_easy_cases.md`). "Only if": after the first move the current tile has at most one feature left, so each later move deletes exactly one, and every tile takes part in as many moves as it has features. "If": an Euler trail of the graph joining each tile to its features (`exists_euler_trail`, from Hierholzer's procedure of `Euler.lean`); walking it, each move deletes exactly the feature between its two tiles (`walk_plays`); a closed trail is cut where a tile is followed by a different tile (`good_split`), as in the note | Compiles |
| `TilesProof/Share1.lean` | `theorem24`, `share1_iff`: sharing number 1. A solution walks the structure graph, each move deleting exactly one feature; conversely an Eulerian trail is walked as a play (`walk_plays1`). `share0_iff`: with sharing number 0 a board is solvable iff it is empty (the case s = 0 of the dichotomy in `tiles_sharing2.md`) | Compiles |
| `TilesProof/Teleports.lean` | `theorem4_teleports`, `no_dead_end`: plays with teleports (`PlaysT`, counting them) and single combos (`PlaysC`); parity is invariant, and on an even board some standard move is always available from a non-empty tile, so greedy play clears it | Compiles |
| `TilesProof/FewestTeleports.lean` | `theorem8`, `theorem8_groups`: lower bound (one run of standard moves lowers N by at most 1, `need_le_run`); upper bound (a longest trail of the structure graph from an odd tile ends on a tile it empties and lowers N by exactly 1, because an even group left behind could be spliced in, `run_exists`); `groupSum_eq_need` (each group has an even number of odd tiles) | Compiles |
| `TilesProof/Corollaries.lean` | `corollary9`, `corollary9_approx` (fewest teleports on J(G)); `sharing_exactly` (copies of a feature, `addTwin`/`pad`, leave solvability unchanged by Proposition 6) | Compiles |
| `TilesProof/Bookworm.lean` | The bookworm puzzles (cells as written digits or blanks with levels, fillings, validity with carries, the level-k question) and Section 4 of `bookworm_in_p.md`: the machines (`step`, `run`, `reach`, `decideLevel`); one counting lemma `run_count` gives Lemmas 1 and 2; `lemma3`; `decideLevel_iff`, `puzzle_iff`, `unique_iff` | Compiles |
| `TilesProof/BookwormDigitFree.lean` | Section 5.1 of `bookworm_in_p.md` (`allows_iff_xsum`: a column allows (c, c') iff e = a + b - s equals n c' - c) and `lemma4`: the step of the level-j machine depends on the digits of the higher levels only through one integer, their signed sum `xsum`. `lemma5` (with `lemma5_zero`, `lemma5_edge`, `lemma5_two`, `lemma5_one`): the capped number of local fillings whose signed sum lands in an interval [lo, hi]; `lemma5_top`, `lemma5_bot`, `lemma5_all` for infinite end points; with the facts behind it (`exists_dsum`: every value between dmin and dmax occurs; `eq_of_dmax`, `eq_of_dmin`: the extremes occur once; `two_fillings`: with two or more blanks the values strictly between occur twice). `lemma6`: the behaviour of a column at level j (`B`, the state map as a function of the one integer; `step_eq_B` is Lemma 4 with it) changes value at no more than 384 integers, so it has at most 385 pieces (the note's bound is 469); proved by tracking change points (`cap_shift`, `changes_next`: a level with blanks multiplies them by at most 4, starting from 6 for the carry test, and a column has blanks of at most 3 levels) | Compiles |
| `TilesProof/BookwormSubtraction.lean` | Section 4.5 of `bookworm_in_p.md`: subtraction with borrows (`SubValid`, `SubPuzzle`) is the addition with relabelled rows (`subValid_iff`, `subPuzzle_iff_puzzle`), so `subPuzzle_iff` decides it; `valid_iff_val`, `puzzle_valid_iff_val`, `subValid_iff_val`: the numeric meaning of validity; `card_fills`: n^b encoded fillings of b blanks; one subtraction example checked by the kernel | Compiles |
| `TilesProof/BookwormPieces.lean` | Sections 5.4 and 5.5 of `bookworm_in_p.md`. The size of the numbers: `B_low`, `B_high` (the behaviours are constant on x ≤ -2n and on x ≥ 2n), `lemma6_window`. The Corollary of Lemma 4 (`image_step_eq`: the states after a column are the images under the behaviour at the integers of the window x_i + [dmin, dmax]) and one integer per piece (`reps`, `image_Icc_eq`, `reachB_eq`). The behaviours without trying digits (`Bdf_eq`): level 1 from Lemma 5's capped counts (`capf`, `B1df`), each next level from the previous one at the representatives of its pieces and the integers just after them (`cntDF`, `Bnext`). `decideDF_iff`; examples in base 10^18 | Compiles |
| `TilesProof/BookwormExactly.lean` | Section 8 of `bookworm_in_p.md`, "exactly c": `ExactlyC`, `PuzzleC`, the machines with counters capped at c + 1 (`stepC`, `runC`, `reachC`, `decideLevelC`), `lemma3C`, `decideLevelC_iff`, `puzzleC_iff`, `puzzleC_one`; examples with exactly two and exactly ten solutions | Compiles |
| `TilesProof/BookwormMerge.lean` | Section 8 of `bookworm_in_p.md`, the referee's remedy: `dead` states (no counter equal to 1) lead only to dead states (`dead_step`) and never accept; the merge `mu1`, lifted to all levels (`mu`), commutes with the merged machines (`stepM`, `mu_step`) and keeps acceptance and the initial states (`acc_mu`, `mu_init`), so `reachM_init`, `card_reachM_le`, `decideLevelM_eq`, `decideLevelM_iff`; `card_live` (6 states instead of 9) and `merge_shrinks_ex` (4 reachable states become 3) checked by the kernel | Compiles |
| `TilesProof/BookwormRestricted.lean` | Section 8 of `bookworm_in_p.md`, restricted cells: `Model` (columns of any kind, seen through their cells `π`, with local fillings `L` that put digits below n at the blanks of each level and 0 elsewhere); the question, the machines and the algorithm for a model; Lemmas 1 to 3 and `Model.decideLevel_iff` for every model; `level_map` (models with the same cells and fillings ask the same question); `plain` and `plain_level` (the original question); `RCol`, `locR`, `restricted`, `restricted_iff`, `restricted_full`; `leading_zero_ex` checked by the kernel | Compiles |
| `TilesProof/BookwormAddends.lean` | Section 8 of `bookworm_in_p.md`, more addends: `QS`, `initS`, `accS` (the machines over any bottom state set); `Shape` (columns with r cells and their local fillings; the question `Shape.Level` with a bottom predicate as parameter) and `Frame` (a deterministic bottom check `T0` from and back to `s0`); Lemmas 1 to 3 and `Frame.decideLevel_iff`; `ColA`, `allowsA`, `ValidA`, `frameA`, `carry_lt`, `validA_iff_path`, `addends_iff`; `levelA_two`; `three_ex1` to `three_ex3` checked by the kernel | Compiles |
| `TilesProof/BookwormCost.lean` | Section 4.4 of `bookworm_in_p.md`, the counting behind the running time of Theorem A0: `lvl`, `upd_agree`, `digit_agree`, `allows_agree`, `step_local`, `step_restr` (a step reads only the digits above its level); `na`, `aboveFills`, `restr`, `restr_mem`, `card_aboveFills`, `card_table`; `na_add_nb`, `card_Q_mono`, `card_Q_pos`; `work`, `work_le`; `C_two`, `C_three` | Compiles |
| `TilesProof/BookwormRegular.lean` | Section 7 of `bookworm_in_p.md` for a fixed base: `yesLang_isRegular`, with the explicit automata `dfaOne` (level 1) and `dfaSucc` (levels 2 and up: sets of reachable states, and a dead state for a digit ≥ n) | Compiles |
| `TilesProof/BookwormExamples.lean` | `section6_ex1` to `section6_ex5`: the note's reading of the printed level-2 algorithm (`paperAlg`) against the true answers, with the kernel evaluating the Section 4 algorithm; `thesis_ex1`, `thesis_ex2`, `thesis_ex4`, `thesis_ex5`: the same for the thesis algorithm (`thesisAlg`) | Compiles |

What is not formalized:

* NP-hardness of Hamiltonian cycle in cubic graphs (Garey, Johnson and Tarjan 1976), which the
  write-up cites. These files do not model running time (Mathlib defines polynomial time for
  Turing machines, `TM2ComputableInPolyTime`, but nothing here is written as one), so
  "polynomial time" appears only as size bounds (`Plays.length_le`, `boardI_size`); that
  `checkPlay` and `boardI` run in polynomial time is read off their definitions, not proved.
* The linear running time in Theorem 2 (only the characterization is proved).
* The linear running times stated for Theorems 7 and 8 of `tiles_easy_cases.md` and for
  Theorems 4 and 24 of Alberti et al.; the NP-hardness in Corollary 9 rests on the cited
  result above.
* From the bookworm note: the running times (Theorems A0 and A; for Theorem A0 the counting
  behind the bound is proved in `BookwormCost.lean`, for the Section 5.5 algorithm only its
  correctness is proved, and the Lean version recomputes the lower levels instead of
  storing their pieces), and the automata argument of Section 7 for a base that is part of
  the input (Büchi's theorem is not in Lean; for a fixed base regularity is proved with the
  explicit automaton). The printed level-2 algorithms of Section 6 are formalized only as the
  note reads them.
