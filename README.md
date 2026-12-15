# CS 208 final project

Evidence and source code for the thesis "Two open questions from FUN 2026: NYT Tiles without
teleports is NP-complete, and level-k bookworm addition puzzles are in P" (Eduard Istrate,
Bishop's University, Fall 2026).

| If you want to check | Go to |
|---|---|
| The full proofs | `research/tiles/tiles_np_complete.md`, `research/tiles/tiles_sharing2.md`, `research/tiles/tiles_easy_cases.md`, `research/bookworm/bookworm_in_p.md` |
| The machine-checked proofs (Lean 4), and what they do not cover | `lean/README.md` |
| The programs | `tiles/`, `bookworm/`; commands to re-run them are below |
| The output behind every number quoted | `evidence/` |
| The referee reports (all referees are AI agents) | `research/tiles/verification/`, `research/bookworm/verification/` |
| What AI did, what failed, what nobody has verified | `AI_USE_LOG.md` |

The proofs, programs and Lean code were written by an AI assistant (Claude). No human expert
has checked the proofs or the Lean definitions. Published papers are linked in
`references/README.md`, not copied here. Some saved logs and reports contain absolute paths of
the computer they were made on; they are left as they were.

Three lines of work live in this folder.

1. **Loop puzzles (first topic).** Are All or Nothing, Water Walk and Remembered Length
   ASP-complete? Sections "Where things stand" to "What would count as being wrong" below.
2. **NYT Tiles (second topic, 19 November 2026).** The open problem of the FUN 2026 paper on
   New York Times games: can a Tiles board be cleared without teleport moves? Result:
   **the problem is NP-complete, already for sharing number 2.** See the next section.
3. **"Bookworm" addition puzzles (third topic, 24-25 November 2026).** An open question of
   another FUN 2026 paper: are level-k addition puzzles still solvable efficiently for
   k > 2? Result: **yes, in polynomial time for every fixed k.** See the section after next.

The assignment brief is not included. The proposal has been presented ("prove that
NYT Tiles is in P"; the last day for proposal presentations is 25 Nov 2026). Defense: 9 Dec 2026.

## NYT Tiles without teleports is NP-complete (19 November 2026)

The paper (Alberti et al., FUN 2026, arXiv:2509.10846) proves the problem linear-time when
any two tiles share at most one feature (sharing number 1) and leaves the general case open.

| What | Status | Read this |
|---|---|---|
| NP-complete in general (3 tiles per vertex of a graph; solvable iff the graph has a Hamiltonian cycle) | Proof written; exhaustive computer checks agree; 4 AI reviewers found no error; no human expert has read it; machine-checked in Lean except the cited NP-hardness of Hamiltonian cycle (row below) | `research/tiles/tiles_np_complete.md` |
| NP-complete already for sharing number 2 (15 tiles per vertex), so sharing number 1 is the only easy case | Proof written; computer checks agree; 3 AI reviewers found no error; no human expert has read it; machine-checked in Lean except the cited NP-hardness of Hamiltonian cycle (last row) | `research/tiles/tiles_sharing2.md` |
| Easy cases: every feature on exactly two tiles; features on identical tile sets can be merged | Proved in the first note, Section 4; both machine-checked in Lean (the linear running time is not) | `research/tiles/tiles_np_complete.md` |
| More easy cases: every tile has at most 2 features; exact formula for the smallest number of teleports at sharing number 1 | Proofs written, each matches exhaustive search on 20,000 random boards; not reviewed by anyone; both (Theorems 7 and 8) and the reduction behind Corollary 9 are machine-checked in Lean | `research/tiles/tiles_easy_cases.md` |
| Already solved by someone else? | Nothing found on 19 Nov 2026; the paper's authors have not been asked | `research/tiles/novelty_check.md` |
| Reviewers' reports and their own programs | | `research/tiles/verification/` |
| Machine-checked proofs (Lean 4 with Mathlib, 8 and 9 December 2026): Theorem 3 as an equivalence for every simple graph (Hamiltonian cycle for maximum degree 3), membership in NP, the parameter list of Theorem 1, Theorem 2, Proposition 6; for the sharing-number-2 note, the parameters of J(G) (Theorem 4), Theorem 5 in both directions, and NP-completeness at sharing number exactly s for every s >= 2; from the paper of Alberti et al., Theorem 4 (with teleports) and Theorem 24 (sharing number 1); for the easy-cases note, Theorems 7 and 8 and the reduction behind Corollary 9; for the bookworm note, the correctness of both algorithms for every level k (Section 4, also for subtraction; Section 5.5, the one that never tries digits, with Lemmas 4 to 6), "exactly c" in place of "exactly one", restricted cells such as "no leading zero", more addends, the referee's merging of dead states (no answer changes), regularity for a fixed base, and the examples of Section 6 | Compiles with no `sorry` and only Lean's three standard axioms. Not in Lean: the cited NP-hardness of Hamiltonian cycle, running times (for Theorem A0 of the bookworm note the counting behind the bound is checked). Lean checks the proofs; that the Lean definitions match the rules and the constructions must be checked by reading them | `lean/README.md` |

The proposal as presented (prove that the problem is in P) is answered in the negative by
this result: a polynomial-time algorithm would now prove P = NP. What can be shown to be in
P are the easy cases in the table above and the addition puzzles of the next section.

Code is in `tiles/`: `game.py` (the rules, a referee, brute-force search), `bruteforce.cpp`
(the same search compiled), `satsolver.py` (the game as a SAT problem), `static_solver.py` and
`static_sat.py` (search over "who is whose partner"), `reduction_v2.py` and
`reduction_share2.py` (the two constructions and their winning walks), `experiments/`.

Re-running (Python 3.10+, `pip install python-sat networkx`, a C++ compiler):

```
mkdir -p tiles/bin && g++ -O2 -std=c++17 -o tiles/bin/bruteforce tiles/bruteforce.cpp
python3 tiles/tests/smoke.py                                   # rules engine and solvers on hand-checkable boards
python3 tiles/experiments/reduction_v2_all_graphs.py 5         # first construction, every connected graph up to 5 vertices (about 90 s)
python3 tiles/experiments/reduction_v2_cbrute.py 900 small 3   # same with the compiled search, up to 6 vertices
python3 tiles/experiments/reduction_v2_cbrute.py 900 n7        # 7 vertices, maximum degree 3
python3 tiles/experiments/both_reductions_structural.py 6000   # both constructions on 234 graphs incl. Petersen (about 6 min)
python3 tiles/experiments/share2_if_direction.py               # sharing-2 construction: 1,560 winning walks replayed
python3 tiles/experiments/share2_gadget_stub.py 420            # rules-only test of the sharing-2 gadget (about 40 min)
python3 tiles/experiments/solver_crosscheck.py 20000 11        # the solvers against each other on random boards
python3 tiles/experiments/cbrute_crosscheck.py                 # compiled search against the Python search
python3 tiles/experiments/easy_cases_check.py                  # the two easy cases of tiles_easy_cases.md (seconds)
cd lean && sh setup.sh && ~/.elan/bin/lake build               # the Lean proof (setup downloads about 7 GB once; first build two to three minutes)
```

The 30-tile board built from the Petersen graph (no Hamiltonian cycle) was searched
exhaustively by a reviewer's solver, not by `tiles/bruteforce.cpp`, which ran out of time on
it; the re-run is in `evidence/tiles/petersen_rerun_with_reviewer_solver.txt`, the solver in
`research/tiles/verification/soundness/` (`tsolve5.c`, driven by `run_list.py`).

What would count as being wrong: one graph without a Hamiltonian cycle whose board can be
cleared without teleports (or the reverse); or a reading of the rules that differs from the
paper's; or a Lean definition (`lean/TilesProof/Basic.lean`, `Construction.lean`) that does
not say what the note says.

## Level-k "bookworm" addition puzzles are in P for every fixed k (24-25 November 2026)

A written addition has some digits erased; level 1 asks whether it can be completed, level 2
whether the level-2 blanks can be filled so that the rest has exactly one solution, and so
on. Chapman, Chung, Demaine, Irino, Hendrickson, Kamata and Uehara (FUN 2026, LIPIcs 366,
article 12) prove the multiplication version complete for the k-th level of the polynomial
hierarchy, state that levels 1 and 2 are polynomial for addition, and ask what happens for
addition at levels above 2.

| What | Status | Read this |
|---|---|---|
| Polynomial time for every fixed level k, also when the base is huge (two algorithms: one tries all digits, one never does) | Proofs written. Both algorithms agree with the definition on all 184,820 instances of several small families and on 130,000 random ones. The correctness of both algorithms (Section 4, every k, also for subtraction; Section 5.5 with Lemmas 4 to 6, Lemma 6 with at most 385 pieces), and of the Section 8 extensions (more addends, restricted cells, "exactly c", the referee's merging of dead states), is machine-checked in Lean (`lean/TilesProof/Bookworm*.lean`), not their running times (for the first algorithm the counting behind its bound is checked); Lean's kernel runs the second one on instances in base 10^18. The second algorithm also agrees with the definition on 32,500 more random instances, with the first algorithm on 4,900 instances with bases 11 to 60, and with a reviewer's own implementation of it on 8,500 instances with bases up to above 2^1100. 0 mismatches. Three rounds of AI review and a final check of the last changes (7 referees and a literature check) found no error in the proofs and no wrong answer of a program; their corrections are in version 0.4, and the few corrections made after the final check were tested but not reviewed again. No human expert has read it | `research/bookworm/bookworm_in_p.md` |
| The two level-2 algorithms found in print (in the FUN paper and in an earlier thesis by one of its authors), read literally, give wrong answers; examples `10_ + 10_ = 2_0`, `10A + 10_ = 2__` and `1A_ + 10_ = 250` | Shown by example. On the four sets of level-2 test instances that contain puzzles with more than one column, the paper's algorithm says "yes" wrongly on 1.0 to 2.1 percent and never says "no" wrongly; the thesis algorithm errs both ways. The published theorems are believed true (the note proves level 2 in the paper's model) | same note, Section 6 |
| What was already known and what is new. Level 1 with counting is in a 2024 report by three of the paper's authors and in a 2025 thesis by one of them. That the problem is in P for fixed k also follows from a classical theorem on finite automata, so the answer is not a surprise. New are the explicit algorithms, the bound for the simpler one, the treatment of large bases, the programs and tests, and the flaws in the printed algorithms | | same note, Sections 2 and 7 |
| Limits in practice | From level 4 on the programs can be slow: when every column has a blank of the top level, the number of states they keep grows into the thousands and beyond (a reviewer's finding, reproduced by `state_growth.py`). A reviewer's experiment suggests a remedy, which is not in the programs | same note, Section 8 |
| Already answered by someone else? | No answer and no erratum found on 24 Nov 2026; the authors have not been asked | `research/bookworm/novelty_check.md` |
| How this problem was chosen (a literature sweep returned 29 candidates, about 15 different problems; ranked shortlist) | | `research/candidates/README.md` |
| Reviewers' reports and their own programs (three rounds and a final check) | | `research/bookworm/verification/`, with `round2/`, `round3/` and `round4/` |

Code is in `bookworm/`: `restoration.py` (the rules, brute force, the algorithm of Section 4,
and the two published algorithms) and `fast.py` (the algorithm of Section 5).
Re-running (Python 3.10+, no extra packages):

```
python3 bookworm/tests/smoke.py                              # hand-checkable puzzles; malformed input is refused
python3 bookworm/tests/fast_unit.py                          # the two lemmas of Section 5 against enumeration
python3 bookworm/experiments/exhaustive_small.py             # every instance of several small families (35 s)
python3 bookworm/experiments/crosscheck.py 20000 1           # random instances, levels 1-4 (5 min)
python3 bookworm/experiments/crosscheck.py 20000 7 planted   # erased correct additions (4 min)
python3 bookworm/experiments/fast_crosscheck.py 10000 3      # Section 5 algorithm, incl. bases above 2^1100 (11 min)
python3 bookworm/experiments/scaling.py                      # running time against the number of columns
python3 bookworm/experiments/planted_errors.py               # 22 deliberate bugs: which test notices which (5 min)
python3 bookworm/experiments/state_growth.py                 # how many states are kept when every column has a top-level blank (6 min, up to 2 GB of memory)
```

What would count as being wrong: one addition puzzle on which `solve` or `solve_fast`
disagrees with `brute_force`; or a reading of the paper's definitions that differs from
Section 1 of the note.

---

# First topic: are three loop puzzles ASP-complete?

Research question: are the pencil puzzles **All or Nothing**, **Water Walk** and
**Remembered Length** ASP-complete? All three were proved NP-complete in arXiv:2510.21938
(Eua-anant et al., 2025-2026), whose conclusion leaves ASP-completeness open.

Proposal (Claude Doc): https://claude.ai/artifact/2r4KtEhCDodtrVQnnkRj1X

## Where things stand (18 November 2026)

| Puzzle | Status | Read this |
|---|---|---|
| Water Walk | Draft proof of ASP-completeness with a 9 x 9 tile. Exhaustive single-tile check and whole-board counts agree with it. Under independent review; no human expert has read it. | `research/waterwalk_asp_proof.md` |
| All or Nothing | Open. Published tile measured (694, 593, 853 ways per exit pair). Small shapes with one way per pair exist; the proof that the rest of the tile cannot be entered is missing. | `research/allornothing_notes.md` |
| Remembered Length | With shaded cells: follows in one step from a known theorem (checked against the engine code, not yet written up or reviewed). Without shaded cells: open, not started. | `research/remembered_length_notes.md` |
| Still open in the literature? | Nothing found on 17-18 Nov 2026. | `research/openness/openness_check.md` |

## Folders

- `checker/` : the Python toolkit. `grid.py` (loops), `waterwalk.py` (rules, slow reference
  solver, fast SAT-based solver), `loopsat.py` (the SAT-based loop enumerator and the argument
  for why it misses nothing), `metacell.py` (turning a source graph into a tiling),
  `waterwalk_gadget.py` (the tiles), `waterwalk_local.py` (exhaustive single-tile analysis),
  `hampath.py` (Hamiltonian path counting), `hamilton.py` (Hamiltonian cycles),
  `experiments/` (one script per result).
- `evidence/` : the saved output of every experiment quoted anywhere in this project.
- `research/` : the draft proof, notes, rule specifications (`rules/`), the openness check,
  and reviewers' reports (`verification/`, when present).
- `references/` : links to the papers used (local copies are not redistributed) and excerpts of the puzz.link engine source. See `references/README.md`.
- `AI_USE_LOG.md` : what AI was used for, and what was and was not verified.

## Re-running the evidence

Python 3.10 or later. The whole-board experiments need one package: `pip install python-sat`.
Run from this folder:

```
python3 -m checker.experiments.waterwalk_local_lemma          # every way through one tile (about 3 min)
python3 -m checker.experiments.waterwalk_parsimony            # solutions vs Hamiltonian cycles on 206 graphs (seconds)
python3 -m checker.experiments.waterwalk_cross_validation     # against an independently written checker (parts A, C, D fast; B about 30 min)
python3 -I research/rules/waterwalk_fixture_check.py          # independent checker vs the engine's own test boards
python3 -m checker.experiments.allornothing_published_tile    # the published All or Nothing tile
python3 -m checker.experiments.allornothing_tile_search 7     # all 7 x 7 shapes of the first family
python3 -m checker.experiments.allornothing_sealed_search 7   # "sealed" family
python3 -m checker.experiments.allornothing_diamond_search 7 9
```

## What would count as being wrong

For Water Walk: one board built from a source graph on which the number of puzzle solutions
differs from the number of Hamiltonian cycles of the graph; or one local picture of the 9 x 9
tile, satisfying the conditions N1-N5 of the proof, that is not one of the three straight
paths; or a reading of the rules that differs from the puzz.link engine.
