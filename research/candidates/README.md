# Candidates for a "this problem is in P" result

Search done on 19 November 2026. Five AI agents swept the FUN 2026, 2024 and 2022 proceedings,
arXiv preprints from 2024 to 2026, the pencil-puzzle literature, and open-problem lists for
solitaire and reconfiguration puzzles. They returned 29 candidates, about 15 different
problems. Their reports are `sweep_*.md` in this folder; the merged list is
`all_candidates.json`. The ranking below is Claude's. Quotes were copied by the agents from
the sources they opened; the quote for candidate 1 was re-read by Claude in the paper text.

**Update, 24 November 2026:** candidate 1 has been worked out. The proof, a second and faster
algorithm, the evidence and the reviewers' reports are in `research/bookworm/`. Two things
turned out differently from the first check below: the uniqueness test for level 1 was
already known (it is in the authors' own 2024 report and 2025 thesis), and the error rate of
the paper's printed level-2 algorithm is 1 to 2 percent inside the paper's own model (the 5
percent quoted below included instances outside it). The other candidates have not been
worked on, and no human has checked anything.

## Ranking

| # | Problem | What the source says | Evidence so far | Main risks |
|---|---|---|---|---|
| 1 | **"Bookworm" addition puzzles at level k** (arithmetical restoration with nested "has a unique solution" conditions), for every fixed k | Chapman, Chung, Demaine, Irino, Hendrickson, Kamata, Uehara, FUN 2026 (LIPIcs 366, paper 12), Open Question 3: "the computational complexity of level-k additive or subtractive restorations for k > 2 remains open. Do such problems climb higher in the polynomial hierarchy, or can they still be solved efficiently?" They prove levels 1 and 2 are in P; with multiplication, level k is complete for the k-th level of the polynomial hierarchy | **Checked by Claude.** A column-by-column algorithm (a tower of counters capped at 2) agrees with brute force on 28,497 random instances at levels 1 to 4, 0 mismatches (`bookworm/`). Side finding: the level-2 algorithm as printed in the paper answers "yes" wrongly on about 5% of random level-2 instances (427 of 9,000); smallest example `10_ + 10_ = 2_0` in base 10, which has 10 solutions | The proof is short, so it may look small. Running time grows like a tower in k. The base is treated as a small number, as in the paper. There is no arXiv version, so a journal version by the authors could settle it first. Claude's reading of the printed algorithm needs a second pair of eyes |
| 2 | **{1,4}-in-8 graph orientation** (every vertex of an 8-regular multigraph must get exactly 1 or exactly 4 incoming half-edges; two kinds of edges) | MIT Hardness Group (Abel, Demaine, Diomidova, Li, Zhou), arXiv:2603.03488, March 2026: "we do not know whether Graph Orientation with {1, 4}-in-8 and {0, 2}-in-2 ... is in P or NP-hard" | By the sweep agent only, not re-checked: a conjecture ("if solvable, then solvable with at most one vertex of in-degree 1", which gives an algorithm by matching) with no counterexample on about 37,000 small instances (`sweep_scripts/orientation_1_4_in_8/`) | Needs a real structural lemma; the general type of problem is NP-hard when the allowed degrees have a gap of 2. Abstract problem, not a named puzzle |
| 3 | **Solo Chess with unlimited moves: one uncapturable king (or pawn) plus rooks** | Brunner, Chung, Coulombe, Demaine, Gomez, Lynch, arXiv:2302.01405 (2023): "We suspect that both of these problems can be solved in polynomial time" | None | Neighbouring cases (king plus bishops, knights or pawns) are NP-complete; the algorithm to generalise is several pages |
| 4 | **Nemesis escape game on trees with multiple edges** | Berge, Dailly, Gerard, FUN 2026 (paper 7): only a "?" in the results table, no stated problem | By the sweep agent only: a bottom-up formula agrees with exhaustive game search on 5,417 small trees (`sweep_scripts/nemesis_multitree_sanity.py`) | Thin: probably a one-page lemma the authors did not write down |
| 5 | **Tetris clearing with only O (2x2) pieces** | MIT Hardness Group, FUN 2026 (paper 32): "leading us to believe that this is plausibly in P, it is still not straightforward to prove due to the row-clearing mechanic" | None | The same paper disproves an old belief that the I-piece case is easy |
| 6 | **Coloured token swapping when the allowed swaps form a complete bipartite graph** | Bilo, Leucci, Martinelli, arXiv:2601.09681 (2026): "we believe the problem to be solvable in polynomial time" | None | A full proof probably needs a long case analysis over graph classes |
| 7 | The Witness with a constant number of rows (2018 conjecture); Impartial Solitaire Clobber on grids (2015 conjecture, which the agent found false on 2 x n boards); Hexasort with bounded parameters | see `sweep_pencil_and_popular.md`, `sweep_structured_and_lists.md` | little or none | older sources, or results that would be "polynomial for each fixed parameter" only |

Checked and dropped by the agents because they are already solved or look hard: Swish with two
symbols per card (shown NP-complete in 2026), Tetris with one piece type other than O
(NP-hard, 2026), KPlumber (solved, 2026), Slant without the no-loop rule (an agent's sketch
suggests NP-hard), Matching Match, Hanano, pile-shuffle sorting.

## Results already in hand for Tiles (same project, no search needed)

`research/tiles/tiles_easy_cases.md`: boards with at most 2 features per tile are decidable
in linear time; exact formula for the smallest number of teleports at sharing number 1.
Proofs written, each checked on 20,000 random boards, not reviewed yet.

## Recommendation

Candidate 1. It is an explicitly stated open question from a 2026 paper, the answer appears
to be "polynomial for every fixed level", the algorithm already exists and passes every test,
and the argument is of a kind that can be written and checked rigorously in the time left.
It also contrasts nicely with the paper's own result that the multiplication version climbs
the whole polynomial hierarchy.
