# AI-use log

The assignment requires disclosure of AI use, preservation of original evidence, and a clear
line between observations and AI-generated material. This log is that record. Tool: Claude
(Anthropic), used through Claude Code inside VS Code, with web search and the ability to run
programs on this computer.

## 17-18 November 2026 (one working session)

**Topic choice.** I first proposed "Does P = NP". Claude argued against it (no original,
verifiable result is achievable in three weeks; the known barrier theorems rule out the
standard techniques) and suggested proving a specific puzzle hard instead. Claude searched
the literature and proposed the open question in the conclusion of arXiv:2510.21938. I
accepted.

**Reading.** Claude downloaded the five papers listed in `references/README.md`, the LaTeX
source of arXiv:2510.21938 (whose figures are drawing code, so tiles can be read off
exactly), and the source code of the puzz.link engine. Claude read the engine's rule checks
for the three puzzles and summarised them. Original files are in `references/`.

**Code.** Claude wrote everything in `checker/`. I did not write code by hand.

**The Water Walk tile.** The idea of lengthening the arms of the published tile to 3 cells
(clue 7) came from Claude, by hand reasoning about which detours are possible. It was then
tested by program. The hand proof and the draft in `research/waterwalk_asp_proof.md` were
written by Claude.

**What is observation and what is AI text.**
- Observations (program output, saved in `evidence/`, re-runnable): all counts of local
  pictures, solutions, Hamiltonian cycles and Hamiltonian paths; all agreement checks.
- AI-written argument (to be checked by a human): the hand proof of the Local Lemma, the
  proof of the theorem, the notes on All or Nothing and Remembered Length.
- Citations: every paper cited was downloaded and opened. Theorem numbers quoted from
  arXiv:2405.08377 (4.9, 4.10, Corollary 5.1) were read in the downloaded text.

**Independent checks that exist.**
- Two solvers on different principles (plain search; SAT solver with an independent
  validator) agree on 3,000 random boards (418,134 solutions).
- A separate Claude agent, which never saw `checker/`, wrote its own Water Walk rule checker
  and solver from the engine source (`research/rules/waterwalk_fixture_check.py`). It
  reproduces the engine's verdict on the engine's 10 test boards, and agrees with
  `checker/` on 13,678 drawings and on every board both could solve
  (`evidence/waterwalk_cross_validation.txt`). A second agent did the same for All or
  Nothing (`research/rules/nothing.md`, `nothing_fixture_check.py`).
- Two further Claude agents were asked to attack the Water Walk proof, one on logic, one by
  rebuilding the computations without seeing `checker/`. Their reports, when finished, are
  in `research/verification/`.

**What failed.** A first run of 8 agents (literature sweep, rule specifications, framework
notes) stopped when the account's usage limit was reached and returned no reports. Three
files that two of those agents had already written survived and are the independent
checkers mentioned above. The literature sweep was redone directly
(`research/openness/openness_check.md`). An exhaustive search for an All or Nothing tile
found shapes with unique paths but no complete tile; two further searches found nothing
(`research/allornothing_notes.md`).

**What has NOT been verified.** No human expert has read the Water Walk proof. "Independent"
above means independent programs and independent AI agents, which is weaker than an
independent person. The claim that Remembered Length with shaded cells is ASP-complete by a
one-step argument has not been checked. Whether the result is already known but unpublished
cannot be checked.

## 18-19 November 2026: NYT Tiles (second topic, same tool)

**What I asked for.** I asked Claude to draft an alternative proposal: prove that an open
problem thought to be easy is in P. Claude picked the open problem in the Conclusions of the
FUN 2026 paper on New York Times games (arXiv:2509.10846): can a Tiles board be cleared
without teleport moves, for arbitrary sharing number? I then asked Claude to prove that this
can be decided in polynomial time.

**What happened.** Claude did not find a polynomial-time algorithm. Reasoning from the
paper's rules, it found the opposite: a reduction from the Hamiltonian cycle problem, which
shows the problem is NP-complete. It then found a second construction that already works for
sharing number 2, the first case the paper leaves open. The ideas, both proofs
(`research/tiles/tiles_np_complete.md`, `research/tiles/tiles_sharing2.md`) and all code in
`tiles/` are Claude's. I did not write code or proofs by hand.

**What is observation and what is AI text.**
- Observations (program output saved in `evidence/tiles/`, re-runnable with the commands in
  `README.md`): every "solvable / not solvable" verdict, every count of graphs, instances
  and mismatches.
- AI-written argument (to be checked by a human): the two proof notes.
- Citations: the FUN 2026 paper was downloaded and read (text and arXiv source are in
  `references/`). For Garey-Johnson-Tarjan 1976 and Pulleyblank 1979 only the bibliographic
  record and abstract were retrieved (Crossref), not the papers themselves.

**Independent checks that exist.**
- Exact solvers on different principles: search over game states in Python (with and
  without pruning) and in C++; a SAT encoding of the game; and two solvers that search over
  "who is whose partner" structures. The Python and partner-structure solvers agree on
  20,000 random boards (the SAT encoding was run on 1,000 of them); the C++ search agrees
  with the Python search on 1,200.
- Seven separate Claude agents were told to find errors. Five refereed the proofs line by
  line, each with programs of its own; two rebuilt the rules, the solvers and the
  constructions from the paper text and the theorem statements without reading `tiles/`.
  None found an error; their wording fixes are in v0.2 of the notes. Their reports and code
  are in `research/tiles/verification/`.
- One reviewer's own compiled solver searched every game state of the 30-tile board built
  from the Petersen graph, which has no Hamiltonian cycle (104 million states): not
  solvable, as the theorem predicts. Claude re-ran that solver and got the same count.
  Claude's own compiled solver did not finish on that board in 20 minutes.
- An eighth agent searched for an earlier solution (arXiv, citation indexes, forums) and
  found none (`research/tiles/novelty_check.md`).

**What failed or could not be done.**
- The request itself: no polynomial-time algorithm was found, and if the proofs are right
  none exists unless P = NP.
- Searching all game states of the smallest unsolvable board of the sharing-2 construction
  (30 tiles) did not finish, in Claude's runs or in a reviewer's. For that construction the
  "not solvable" side is confirmed by computer only through three basic facts proved in the
  first note, plus a rules-only search on a 20-tile test of the gadget.

**What has NOT been verified.** No human has read the proofs. "Independent" means separate
AI agents and separate programs, which is weaker than an independent person. The novelty
search cannot see unpublished work, and the paper's authors have not been asked.

## 19-25 November 2026: looking for a problem that is in P, and the bookworm addition puzzles (third topic, same tool)

**What I asked for.** After the Tiles result went the other way, I asked Claude whether there
were other open problems that could be shown to be solvable in polynomial time, and then to
prove one.

**What happened.**
- Claude ran a literature search with five AI agents (FUN 2026, 2024 and 2022 proceedings,
  arXiv 2024 to 2026, pencil-puzzle papers, open-problem lists). They returned 29 candidates,
  about 15 different problems; Claude ranked them (`research/candidates/README.md`).
- Claude picked Open Question 3 of Chapman et al., FUN 2026: are "level-k" addition puzzles
  still solvable efficiently for k > 2? It wrote an algorithm and a proof that the answer is
  yes for every fixed k (`research/bookworm/bookworm_in_p.md`), and all code in `bookworm/`.
- The first algorithm tries every digit, so its running time grows with the base; the first
  version of the note said so. A literature-check agent then found an earlier thesis by one
  of the paper's authors that states a bound in the number of digits of the base, and Claude
  added a second algorithm that never tries digits one by one and also works for bases with
  more than a thousand bits (Section 5 of the note). The first referee, whose report came in
  shortly afterwards, asked for the same improvement.
- While testing, Claude found that the level-2 algorithm as printed in the paper gives wrong
  "yes" answers. The literature check found an earlier thesis by one of the authors; its
  algorithm gives wrong answers in both directions. Small examples are in Section 6.
- Two claims of earlier versions turned out to be wrong and were corrected. Version 0.1
  presented the test "does this puzzle have exactly one solution" as new; the literature
  check found it in a 2024 report by three of the paper's authors and in a 2025 thesis by one
  of them. Version 0.2 said that a classical theorem about finite automata does not cover a
  base that is part of the input; a reviewer showed that it does. So the answer "polynomial
  for every fixed k" is not a surprise to an expert. What is new, as far as the search could
  tell, is the explicit algorithms, the bound for the simpler one, the treatment of large
  bases, the programs and tests, and the errors in the two printed algorithms.
- Claude also wrote two smaller polynomial-time results for Tiles
  (`research/tiles/tiles_easy_cases.md`).

The choice of problem, the algorithms, the proofs and the code are Claude's. The idea of the
capped counters was first sketched by one of the search agents and then worked out by Claude.
I did not write code or proofs by hand.

**What is observation and what is AI text.**
- Observations (program output in `evidence/bookworm/` and
  `evidence/tiles/easy_cases_check.txt`, re-runnable with the commands in `README.md`): all
  counts of instances and mismatches, the timings, the error counts of the two printed
  algorithms, the planted-error table, the sizes of the state sets.
- AI-written argument (to be checked by a human): the proofs in Sections 4 and 5 of the
  bookworm note; the reading of the paper's printed algorithm and of the thesis algorithm
  (Section 6); the remark about the classical theorem (Section 7); the two Tiles proofs.
- Citations: the FUN paper, the thesis and the technical report were downloaded and read
  (copies in `references/papers/`). The thesis and the report are in Japanese and were read by
  AI from the extracted text. For the other references mostly only bibliographic records or
  abstracts were retrieved (one lemma was read in a preprint, one entry in a compendium); the
  reference list of the note says which.

**Independent checks that exist.**
- A program that follows the definition literally, against both algorithms: all 184,820
  instances of several small families and 130,000 random instances, and 32,500 more random
  instances for the second algorithm alone, with no mismatch. In these runs every filling
  returned with a "yes" was checked against the definition (208,116 and 185,468 fillings).
  For bases too large for that program: the two algorithms against each other (4,900
  instances, fillings checked with the first algorithm), and the second algorithm against a
  reviewer's own implementation of it (8,500 instances with bases up to above 2^1100, each
  program's filling checked by the other), with no mismatch.
- Review by separate Claude agents that were told to find errors, in three rounds and a
  final check. Round 1: one referee (who wrote an implementation before reading the
  project's code) and one literature check. Round 2: one referee for the second algorithm
  (again with an implementation of their own), one for the statements about earlier work,
  one audit of every number. Round 3: one referee for the rewritten code and one for the
  corrected text. Final check: one referee for everything that changed after round 3.
  None found an error in a proof or a wrong answer of a program. They did find mistakes in
  the text and the code, corrected in versions 0.3 and 0.4: false or too favourable
  sentences about the experiments, a crash of the program for bases from 2^1024 on, slow
  bookkeeping (twice), a missing output at level 1, missing checks of the input, inexact
  attributions, and the two points above.
- The round-3 code referee compared the programs with their own on about 3.2 million
  instances (3,060,065 enumerated exhaustively, 166,000 random) without a disagreement.
  After the last changes to the programs, Claude ran that referee's test programs again on
  1.45 million of these instances; the outputs equal the referee's logs apart from timings
  and one intended change of an error message (`evidence/bookworm/referee_tests_rerun/`).
- Planted errors (`bookworm/experiments/planted_errors.py`): 22 deliberate one-line bugs, 20
  of them designed by a referee. Each is noticed by at least one of the three test scripts,
  but not by every script: the hand-checkable test notices 15, the unit test 20, the
  exhaustive run 20. Before the scripts were extended on the referee's advice, three bugs
  passed the exhaustive run.
- Reports and the reviewers' own programs are in `research/bookworm/verification/`.

**What failed or could not be done.**
- The literature check could not search DBLP or Google Scholar.
- For large bases with more than a few blanks, no program that follows the definition can
  run. Up to base 80 the second algorithm was compared with programs that try all digits;
  beyond that the check is one implementation of the second algorithm against another.
- Version 0.1 was only polynomial in the base, not in the length of the input; this was fixed
  by the second algorithm.
- The first run of review round 3 was cut off by the usage limit of my account before the
  referees had written anything down. Their partial outputs were kept and the round was run
  again.
- From level 4 on the programs can be slow. A referee found that when every column has a
  blank of the top level, the number of states grows into the thousands at level 4 and the
  tens of thousands at level 5 (35 s for 500 columns in the referee's run; up to 159,000
  states and about two and a half minutes in Claude's own runs of the same kind). The theorem is not
  affected (the bound is a constant for fixed k, but an astronomically large one). Another
  referee tried a remedy in a patched copy; it is not in the project's programs.

**What has NOT been verified.** No human has read the proofs or the claims about the two
printed algorithms. The corrections made after the final check (a few sentences of the note,
two small checks in the programs) were tested but not reviewed again. The authors of the
paper have not been asked whether they already know the answer or the flaws. The reading of
the Japanese texts, in particular of the thesis algorithm, should be confirmed by someone
who reads Japanese. The remark that the classical theorem covers a base in the input is a
reviewer's argument with a program check for levels 1 to 3. The two Tiles easy-case proofs
have not been reviewed by anyone. The other candidates on the shortlist were not
investigated beyond the search agents' own quick tests.

## December 2026: a machine-checked proof of the Tiles result (same tool)

**What I asked for.** Before the defense I asked Claude whether the Tiles proof could be
checked in Lean, and then to formalize as much of it as possible in the time left.

**What happened.**
- Claude wrote a Lean 4 project with the Mathlib library in `lean/`; I installed Lean with
  `lean/setup.sh`. `lean/README.md` lists every file and what it proves.
- It stated the rules of the game in Lean (`Basic.lean`: tiles as sets of features, standard
  moves, plays, "solvable without teleports") and built the board I(G) of Section 5 of the
  first note (`Construction.lean`).
- It then proved, for every board or every simple graph as the note states them: Facts 1 to 3;
  both directions of Theorem 3 and, with Euler's theorem (also proved), Theorem 3 as an
  equivalence, in the form with spanning closed trails and in the form with Hamiltonian cycles
  for maximum degree 3; membership in NP (a solution of a board with n tiles has at most
  n(n-1)/2 moves, and a checker accepts exactly the winning plays); the parameter list of
  Theorem 1; Theorem 2; and Proposition 6.
- Later the same day it built J(G), the sharing-number-2 construction of the second note
  (`BoardJ.lean`), and proved its parameters (Theorem 4) and the "only if" direction of
  Theorem 5 (`OnlyIfJ.lean`). The gadget's partner table (Lemma 1) is checked by Lean's kernel
  over all 729 states of the six internal links.
- On 9 December it proved the "if" direction of Theorem 5 (`IfJ.lean`): the first lap around a
  Hamiltonian cycle is a valid play, with an exact description of what it removes, and the
  tiles left after it are cleared by an Euler circuit, using the trail lemma behind Theorem 2.
  The gadget's local tables are checked by the kernel. With both directions, Theorem 5 is an
  equivalence in Lean (`theorem5`), and `theorem4_reduction` states the whole reduction of
  Theorem 4 (size, parameters, sharing number exactly 2, correctness) as one theorem.
- Also on 9 December it proved Theorem 7 of `tiles_easy_cases.md` (tiles with at most two
  features) in both directions (`TwoFeatures.lean`), a result nobody had reviewed. The "if"
  direction walks an Euler trail of the graph that joins each tile to its features, and cuts a
  closed trail where a tile is followed by a different tile, as the note does.
- Later on 9 December it added, in the same way: Theorem 24 of Alberti et al. and the
  resulting test for sharing number 1 (`Share1.lean`); their Theorem 4, the game with
  teleports, with the extra fact that a solvable board never reaches a dead end
  (`Teleports.lean`); Theorem 8 of `tiles_easy_cases.md`, the fewest teleports at sharing
  number 1, both bounds and with the note's own formula (`FewestTeleports.lean`); and the
  reduction behind Corollary 9 and NP-completeness at sharing number exactly s for every
  s >= 2 (`Corollaries.lean`).
- Also on 9 December, at my request to formalize everything it could, it formalized the
  bookworm puzzles (`Bookworm.lean`): the rules (written digits, blanks with levels, fillings,
  carries, the level-k question) and the correctness of the algorithm of Section 4 of
  `bookworm_in_p.md` for every level k (Lemmas 1 to 3 and the outermost quantifier). In
  `BookwormExamples.lean` Lean's kernel runs that algorithm on the examples of Section 6 of the
  note: on the three examples of Section 6.1 the level-2 algorithm printed in the FUN paper, as
  the note reads it, answers "yes" while the true answer is "no", and the thesis algorithm of
  Section 6.2, as the note reads it, errs in both directions on the note's examples. In
  `BookwormSubtraction.lean` it proved that subtraction with borrows is the same question with
  the rows relabelled (Section 4.5), and that validity with carries holds exactly when the
  numbers spelled by the rows add up, which checks that definition. From Section 5 (the
  algorithm that never tries digits) it proved Lemmas 4, 5 and 6 in `BookwormDigitFree.lean`:
  a step depends on the digits only through one number; counting the fillings that land in an
  interval (later also for infinite end points); and the behaviour of a column has at most 385 pieces, a
  little better than the note's 469. In `BookwormPieces.lean` it proved the remark on the size
  of the numbers and the correctness of the algorithm of Section 5.5, the one that never tries
  digits; Lean's kernel runs that algorithm on instances in base 10^18 at levels 2 and 3. In
  `BookwormRegular.lean` it proved that for a fixed base the yes-instances form a regular
  language (the fixed-base part of the remark in Section 7), with the explicit automaton, and in
  `BookwormExactly.lean` that the Section 4 algorithm with counters capped at c + 1 decides
  the question with "exactly c" in place of "exactly one", for every c (Section 8). In
  `BookwormMerge.lean` it proved that the remedy the round-4 referee tried in Section 8,
  merging the level-1 states in which no counter equals 1, changes no answer at any level
  k >= 2 (the referee had argued this and tested it on 175,345 instances). In
  `BookwormRestricted.lean` it redid the Section 4 proofs once for columns of any kind with
  their own sets of fillings, which gives the extension to restricted cells of Section 8 (for
  example "no leading zero"); the kernel checks an instance where "no leading zero" changes the
  answer. In `BookwormAddends.lean` it redid them once more for any deterministic check of
  one column at a time, which gives the extension to more addends (carries up to the number
  of addends minus 1), checked against the original question for two addends and run by the
  kernel on puzzles with three addends. In `BookwormCost.lean` it proved the counting behind
  the running time of Theorem A0: a step reads only the digits of the levels above, so the
  tables of the note have the stated sizes, and the work per column is at most the note's
  bound (the time itself is not modelled). The Lean project is now about 15,300 lines.
- The proofs are Claude's; Lean's kernel checked them. There is no `sorry` (an unproved step)
  anywhere, and `#print axioms` shows only Lean's three standard axioms.

**What failed or could not be done.**
- The first installation attempt stopped with a download error from Lake; the installation
  was completed afterwards.
- Importing all of Mathlib made every build take about four and a half minutes; importing only
  the files needed brought it down to seconds.
- The Lean files do not model running time (Mathlib defines polynomial time for Turing
  machines, `TM2ComputableInPolyTime`, but nothing here is written as a Turing machine), so
  "polynomial time" appears only as size bounds; that the construction and the checker run in
  polynomial time, and that Theorem 2's test runs in linear time, is not proved.
- Not formalized: the NP-hardness of Hamiltonian cycle in cubic graphs (Garey, Johnson and
  Tarjan 1976, cited), and running times (for the bookworm algorithms their correctness is
  proved, and for the first one the counting behind its bound).
- The "if" direction of Theorem 5 was left out on 8 December because the usage window was
  running out, and finished on 9 December.

**What has NOT been verified.** Lean checks that the proofs prove the Lean statements. Whether
those statements say what the notes say (the encoding of tiles as bit masks and of a play as a
list of tiles, the constructions I(G) and J(G), the definitions of trail, Hamiltonian cycle and degree)
has to be checked by reading `Basic.lean`, `Construction.lean`, `BoardJ.lean`, the definitions
at the top of `Bookworm.lean` (cells, fillings, validity, the level-k question; validity is
also proved equivalent to the numbers adding up, and the fillings of b blanks are proved to be
n^b in number) and the
statements of the main theorems. No human has done that yet.

## 13-15 December 2026: the final thesis and this repository (same tool)

- I asked Claude to write the final thesis in the structure the course requires. Claude drafted
  all sections from the notes, the saved outputs and this log. I filled in the title page and the
  entry about the presentation. No examination feedback was given at the presentation.
- I asked for the code and evidence to go in a GitHub repository linked from the thesis. Claude
  prepared it: it left out the published papers, the course documents and the slides, replaced an
  absolute path in three review scripts by a relative one, and added a start page to `README.md`.
  Saved outputs were not changed.
