# Round 4 referee report, lens: the changes from version 0.3 to version 0.4

Date: 25 November 2026. Reviewer: AI agent (Claude), adversarial referee.
Scope: only what differs between note v0.3 (as read in round 3) and note v0.4, the changed
programs, the README section and the last entry of AI_USE_LOG.md. Nothing else was re-reviewed.

## Plan

0. Completeness of the author's list of changes (diff of the note; changed program files).
1. Round-3 points: C1 to C6 (code lens) and the 20 text points. Table: taken up? fix correct?
2. New mathematics and new claims: (a) induction in "Size of the numbers" (5.4);
   (b) Section 8 "possible remedy, not tried" (by argument and by program);
   (c) 6.3 sentence on the thesis's model and "restricted cells"; (d) Section 7 rewordings;
   (e) changed sentences of Sections 1, 2, 6.
3. Numbers in the changed passages of 6.3, 8, 9, 10 against evidence files, round-3 reports and
   logs, and referee_tests_rerun.
4. Programs: check_instance; fast_unit.py; exhaustive_small.py; planted_errors.py;
   state_growth.py. Runs of smoke.py, fast_unit.py, exhaustive_small.py.
5. README section and AI_USE_LOG last entry.

Results are appended below after each check.

## Check 0. Is the author's list of changes complete?

* `diff note_v0.3_as_reviewed_in_round3.md bookworm_in_p.md` reproduced by me is byte-identical
  to `note_diff_v0.3_to_v0.4.txt` (314 lines). So the diff file is a true diff of the two files.
  (Whether the v0.3 file is the one the round-3 referees read cannot be proved from a hash; see
  check 1, where the round-3 quotations are matched against it.)
* The author's list of changed passages of the note is complete with one addition: Section 2,
  the heading line "Two limits." is unchanged but now stands over THREE bullets (issue D1).
  Every hunk of the diff falls in a passage the author lists (Status; 1 last paragraph; 2 fourth
  bullet and new limit; 5 notation, (2), "Size of the numbers", 5.5 step 1 and parenthesis;
  6 first paragraph, 6.3; 7 second and third bullet; 8; 9; 10).
* Programs. Modification times: `fast.py`, `restoration.py` 00:16:00; `fast_unit.py`, `smoke.py`
  00:16:25; `exhaustive_small.py` 00:17:04; `planted_errors.py`, `state_growth.py` 00:18:26;
  `crosscheck.py`, `fast_crosscheck.py`, `scaling.py` untouched since 24 Nov (18:57, 17:30).
  There is no v0.3 copy of the programs in the project, so "what changed in the programs" could
  only be checked by reading the current files against the round-3 descriptions of the old
  ones (the round-3 code report describes `assert` for the level check; the round-3 text report
  describes `fast_unit.py` importing `SIGN`, `exhaustive_small.py` comparing answers only and
  having 19 families with 110,032 instances). I found no change beyond the author's list, but
  this is a comparison with descriptions, not a diff. (Unresolved U1.)
* All nine files in `evidence/bookworm/` carry the same modification time (00:30:57) and all
  eight in `referee_tests_rerun/` the same (00:37:32), so they were copied into place together;
  the times do not show when each was produced. Against the round-3 reruns
  (`round3/text_rerun_*.txt`) the timing fields of `crosscheck`, `crosscheck_planted`,
  `fast_crosscheck` and `scaling` all differ and every count is equal, so these are new runs
  with unchanged results.

## Check 1. The round-3 points, one by one

"Done" = dealt with in v0.4 and the fix is right. Where the fix is a program, it was tested in
check 4. Issue numbers D.. refer to the list at the end of this report.

### 1a. Code lens (C1 to C6)

| # | Round-3 point | v0.4 | Fix right? |
|---|---|---|---|
| C1 | profile cache keyed by the whole column | Not taken up, and said so (Section 10, "Not taken up"; also in the round-3 table: "which wastes memory"). `fast.py` lines 162/172 unchanged | Honest. Nothing to check |
| C2 | input validation only by `assert`; written digits >= base not rejected | `check_instance(inst, k)` in `restoration.py`, called by `brute_force`, `solve`, `exactly_one_statement`, `has_unique_solution`, `solve_fast`, `exactly_one_fast`; four cases in `smoke.py`; sentence in Section 9 | Yes for what the note claims (base below 2, digit outside the base, blank above k: refused with ValueError on all nine entry points that lead to a solver, also under `python3 -O`, since no assert is involved). Both referee examples are refused. Gap: the shape of a cell is not checked (D9, check 4a) |
| C3 | 5.5 says digits are chosen "at the end" | Parenthesis added in "Returning a filling": "(The program chooses these digits already when it forms the element, which comes to the same.)" | Yes. (Exactly: the program chooses digits once per piece and column, before the elements are formed; same result) |
| C4 | 36 / 153 / 79 are maxima of one sample | Section 8, first bullet: "These are the maxima of one sample; a referee's larger sample of the same kind gave 37, 313 and 944" | Yes; numbers equal `code_logs/code_random_huge.log` (widest 37, 313, 944) |
| C5 | sets R_i grow at levels 4 and 5 when every column has a top-level blank | Section 2 (new limit), Section 8 (new paragraphs), Section 9 (scaling row qualified; new row), `state_growth.py` and its output; README row "Limits in practice"; AI log | Yes in substance; numbers in check 3. Remarks D2, D5, D6 (wording) |
| C6 | "at most 0.07 s" | "under 0.1 s per instance" (already in the v0.3 file as reviewed) | Yes: largest Part 4 time in the regenerated `fast_crosscheck.txt` is 0.077 s |

### 1b. Text lens

The round-3 list has 10 minor points (N4, T2, T4, T7, R1, R2, L1 to L4), 10 labelled wording
points (T1, T3, T5, T6, T8 to T11, N2, N3) and three collective rows (R3 to R6, L5 to L8,
comments in code). All are listed.

| # | Round-3 point | v0.4 | Fix right? |
|---|---|---|---|
| N4 | planted-error row described too favourably; no log; add base 3 with two columns; own signs in `fast_unit.py` | Row rewritten; `planted_errors.py` with saved output; new family in `exhaustive_small.py`; `MY_SIGN` in `fast_unit.py`; last sentence of "What the checks do not cover" | Yes. Counts equal `planted_errors.txt` (check 3). D7 is now caught by the exhaustive run (441 lines), W5 by `fast_unit.py`. D6 and D8 still pass `smoke.py` and the whole exhaustive run; the row says so ("not two dropped cut points") |
| T2 | counting argument "in the earlier report and thesis" | 6.3: "is in the earlier thesis, and the result is stated in the earlier report" | Yes |
| T4 | Section 6 opening: "The results ... are true" | "I believe that the results they are meant to prove are true, at least in the paper's model"; 6.3 new sentence on the thesis's model | First part yes. The new sentence in 6.3 claims more than the note shows: issue D3 |
| T7 | "explicit and small bounds"; "any usable bound" | Section 2 fourth bullet and Section 7 reworded (the referee's own wording) | Yes. "the bounds for k = 2 and 3" in Section 7 are bounds of Theorem A0 only (72 n^3 m and about 4.8 million n^3 m); fine since "machines of Section 4" stands next to it |
| T1 | Section 1: "earlier texts ... state O(m log n)" | "the thesis of one of its authors states O(m log n) and the report of three of them linear time in m" | Yes |
| T3 | "is the completeness of" | "follows from the completeness of ..."; "the paper proves its theorem without this reference"; added: thesis Section 5.3 and the fewest clues problem | Yes for "follows from" (hardness for arbitrary formulae from the 3-CNF case; membership is immediate). The added clause repeats the round-3 report's reading of the Japanese ("can perhaps be treated as the FCP version"); I did not re-read the Japanese (U5) |
| T5 | "the six examples of Section 6" | "the five examples of Section 6 and one of the round-1 referee's" | Yes: five in Section 6, six `published(...)` calls in `smoke.py` |
| T6 | symbol clashes | Partly, as the author says. A, S -> r+, r-; "a addends" -> p; "exactly t" -> h; b and t explained at the head of Section 5 | The explanation is right. New small clashes: h is also the column index of Section 4.2 ("run_j(U, h)", "U_h"), and p is the index of the pieces in Lemma 6. Wording only (D12) |
| T8 | induction for "constant on the tails" | written out | Correct; one step is implicit (check 2a, D4) |
| T9 | say "merged" in step 1 | step 1 of 5.5 and "formed from merged pieces" | Yes |
| T10 | 12,800 instances: level 3 only to base 12; 9,500 / 3,300; end-of-column mark | all three in the text | Yes; equal to the round-3 report (4,500 + 3,000 + 300 + 5,000; 9,500 + 3,300 = 12,800) |
| T11 | who is "I" | Status: "'I' in this note is that assistant" | Yes |
| N2 | quoted verdict of the earlier-work referee | "Correct with fixes." | Yes, verbatim (`round2/priorwork_report.md` line 11). But the same defect is now in the new round-3 table: D8 |
| N3 | "no program that follows the definition can run there" | "For bases above 60 with more than a few blanks, no program that follows the definition or tries all digits can run ... (With at most three blanks the round-2 audit ...)" | Partly. The added words "or tries all digits" make the sentence false again: issue D7 |
| R1 | README: 45,900 read as against the definition | split into 32,500 / 4,900 / 8,500 | Yes |
| R2 | README: "The published theorems themselves are true" | "are believed true (the note proves level 2 in the paper's model)" | Yes |
| R3 to R6 | README heading; "printed so far"; "1.1 to 2.1 percent of the level-2 test instances"; "three of the paper's authors (2024-2025)" | all four changed | Yes (percentages: check 3) |
| L1 | AI log: "Every filling ... was checked" | "In these runs every filling returned with a 'yes' was checked against the definition (208,116 and 185,468 fillings)" | Yes: 185,468 = 55,438 + 109,420 + 20,610; and the exhaustive run now checks its fillings |
| L2 | AI log: "first draft" | "Version 0.1 ... Version 0.2 ..." | Yes |
| L3 | AI log: bases above 60 | "with more than a few blanks, no program that follows the definition can run" | Yes (the log does not have the words "or tries all digits") |
| L4 | AI log: planted errors | rewritten with 22 / 15 / 20 / 20 | Yes, with one inexact clause (check 5, D15) |
| L5 to L8 | AI log: "the authors' own"; "small bounds"; "all corrected"; "only bibliographic records" | all four changed | Yes |
| L9 | AI log: "Claude noticed this itself" (could not be verified) | now: a literature-check agent found the earlier texts, then Claude added the second algorithm; "The first referee, whose report came in shortly afterwards, asked for the same improvement" | Consistent with the file times known from round 3 (novelty check 18:04, `fast.py` about 18:09, referee report 18:22). Still not verifiable from the files (U6) |
| comments | `restoration.py` "the earlier version"; `smoke.py` "105 + 100"; docstring of `exhaustive_small.py` | all three corrected (`restoration.py` line 385, `smoke.py` line 55, docstring) | Yes |
| (body of the round-3 report, not in its list) | 6.1 "Lemma 17 is correct; the round-1 referee checked it" would be exact with "for bases 2 to 7" | not changed | not required |

Result of check 1: of 6 + 23 rows, all are dealt with or openly declined (C1; rest of T6). Two
fixes introduce a new inexact statement (T4 -> D3, N3 -> D7) and one known defect reappears in
new text (N2 -> D8). The sentence of Section 10 "Round 3 found that a few of the 47 points had
been corrected only in part (wording); these are corrected in version 0.4" is slightly too
strong on both counts: two of the remainders were rated minor, not wording (T2, T4), and one
(T6) is, by the same section's "Not taken up", still only partly corrected (D13).

## Check 2. New mathematics and new claims in the note

### 2(a) The induction in "Size of the numbers" (Section 5.4)

Read step by step.

1. Setting: [Dmin_j, Dmax_j] = range of the signed sum of all blanks of levels 1..j of the
   column, Dmin_0 = Dmax_0 = 0. Then Dmax_j = Dmax_{j-1} + dmax(level j) and likewise for Dmin
   (fact (i) of Lemma 5 for each level). The text uses this without saying it.
2. Claim: beta_j is constant on L_j = {x : x + Dmax_j <= -2} and on U_j = {x : x + Dmin_j >= n+1}.
3. j = 0: chi(x) = none for x <= -2 and x >= n+1. Right (the four numbers are -1, 0, n-1, n).
4. Step: x in L_j, w a local filling at level j, x' = x + d(w). Since d(w) <= dmax(level j),
   x' + Dmax_{j-1} <= x + dmax(level j) + Dmax_{j-1} = x + Dmax_j <= -2, so x' is in L_{j-1}.
   Right. Hence beta_{j-1}(x') = Z, one value for all such x and w, and
   beta_j(x) = "cap(number of local fillings at level j) on Z, 0 elsewhere". Right for j >= 2.
5. j = 1, where "none" is not counted: Z = none, and beta_1(x)(P) = cap(number of w with
   chi(x') = P) = 0 for every pair P. So beta_1 is the zero function on L_1 and on U_1: constant.
   The sentence "beta_j(x) depends only on the number of local fillings, not on x" is true here
   too (it does not even depend on that number). The text does not single out j = 1; the
   argument covers it. Wording at most (D4).
6. Other side with Dmin: x' + Dmin_{j-1} >= x + Dmin_j >= n+1. Right.
7. "-(n-1) <= Dmin_j and Dmax_j <= 2(n-1), so the two sets contain all x <= -2n and all
   x >= 2n": -2n + 2(n-1) = -2 and 2n - (n-1) = n+1. Right.
8. "if neighbouring pieces with equal values are merged ..., all end points of pieces lie
   between -2n and 2n": merged pieces are the maximal stretches of constancy, so the first
   ends at -2n or later and the last begins at 2n or earlier; every finite end point lies in
   [-2n, 2n]. Right.
9. Last sentence, numbers formed from merged pieces: lo_p in [-2n+1, 2n], hi_p in [-2n, 2n-1],
   0 <= dmax <= 2(n-1), -(n-1) <= dmin <= 0, so the four numbers lie in [-4n+3, 3n-1], inside
   [-4n, 4n]. Right. For j = 1 the pieces with value "none" are not used at all.

By program (`diff_check2_induction.py`, output `diff_check2_induction_output.txt`):

* From the definition, by enumeration of digits, nothing of `bookworm/` used: bases 2 to 7,
  all 125 patterns of cells (written / blank of level 1 to 4), j = 0 to 4: 3,750 cases, the
  claim of step 2 holds in all, on the window [-4n-8, 4n+8]. The claim is sharp in every case:
  the value changes at the first x outside L_j and at the first x outside U_j. For j = 1 the
  value on both sets is the zero function in all 750 cases.
* The program: `bookworm.fast.lift` for 16 bases up to 2^2000 + 1, all 343 patterns with
  levels up to 6, levels 1 to 6 (32,928 lifts): all end points in [-2n, 2n], the extreme 2n is
  attained; all numbers formed from the merged pieces within [-4n, 4n] (largest 2.5 n, i.e.
  2n + 1 for n = 2). No neighbouring pieces with equal values in any output.

Verdict: the induction is correct and complete. No issue beyond D4 (wording).

### 2(b) Section 8, "A possible remedy, not tried"

By argument.

* The level-1 states without a counter equal to 1 are (0,0), (0,2), (2,0), (2,2): four. Call
  the set DEAD. T_1(beta)(q)_c' = cap(sum over c of beta((c,c')) q_c); with q_c in {0, 2} every
  term is 0 or at least 2, so the result is again in DEAD. Acc_1 = {q_0 = 1} does not meet DEAD.
  So a state of DEAD never becomes accepting. True. 9 - 4 + 1 = 6. True.
  (The justification in brackets, "sums of products of numbers from {0, 2}", is loose: the
  factor beta((c,c')) can be 1. What is used is that each term is a multiple of a counter.)
* Higher levels. Let pi map Q_1 onto the 6-state quotient. pi commutes with every T_1(beta) and
  Acc_1 is a union of classes. For a level-2 state g put (Pi g)(q') = cap(sum of g(q) over q
  with pi(q) = q'). By (1), Pi commutes with T_2(beta) built over the quotient, and
  cap(sum of g over Acc_1) is unchanged, so Acc_2 is the preimage of the quotient's accepting
  set. The same step repeats at every level. Hence no answer changes at any level k >= 2. True.
* One restriction that the sentence does not state: the level-1 EXISTENCE question (k = 1)
  reads "component 0 is not 0", for which (2,0) and (2,2) are accepting. The merge is only
  for the machines used under an EXISTS! (k >= 2, and the uniqueness test). The text says
  "can no longer lead to 'exactly one'", so this is implied. No issue.

By program (`diff_check2_remedy.py`, output `diff_check2_remedy_output.txt`):

* All 81 conceivable level-1 behaviours: DEAD is closed. The coarsest partition of Q_1 that
  respects acceptance and all 81 behaviours has exactly 6 classes: DEAD and five single states.
  The same 6 classes result from the behaviours that actually occur for columns in base 2
  (15 behaviours), base 3 (18) and base 4 (17). So "6 states instead of 9" is right, and 6 is
  the minimum for level 1.
* `solve_fast` with the four states merged (patched in memory, no file changed) against the
  definition: every instance of base 2 with one column (levels 2, 3, 4), bases 3 and 4 with one
  column (levels 2, 3), base 2 with two columns (levels 2, 3), base 3 with two columns
  (level 2): 163,345 instances, 0 wrong answers, 0 wrong fillings. Random instances, bases 2 to
  4, 2 to 5 columns, levels 2 to 5: 12,000, 0 wrong answers, 0 wrong fillings.
* I also tried the remedy on the family of `state_growth.py` (same generator, my seed, three
  instances per size, answers identical with and without the merge). Largest set R_i without
  -> with the merge: level 2: 6 -> 3. Level 3, 1,000 columns: 54 -> 6. Level 4, 1,000 columns:
  625 to 1,772 -> 54 (in all six instances; 2.00 s -> 0.07 s for the slowest). Level 5,
  125 columns: 5,951 -> 286, 1,752 -> 143, 1,692 -> 482. So the remedy is not only valid; on
  these instances it removes the growth at level 4 up to 1,000 columns. This is my experiment
  on few instances, not a claim of the note; it is offered to the author as a result that
  could replace "not tried". (Not tested: more than 1,000 columns, level 5 beyond 125.)

Verdict: both statements are true; "6 instead of 9" is right.

### 2(c) Section 6.3, the sentence on the thesis's own model

"For the thesis's own model, which forbids leading zeros, this note gives polynomial time in n
and m through the algorithm of Section 4 with restricted cells (Section 8), but not the bound
O(m log n) that the thesis states."

* The mathematics is right: the proofs of Lemmas 1 to 3 and of 4.4 use only that a filling is
  a free choice of one local filling per column, which stays true when each blank has its own
  set of allowed digits; the n^3 bound is unchanged. The leading-zero rule is a restriction of
  the leading cells (and excludes instances with a written leading 0).
* But "this note gives" is more than the note contains. Section 8 has one sentence on
  restricted cells ("let the local fillings range over the allowed digits"), under the heading
  "Extensions", without a proof; neither theorem states it; the project's programs do not
  implement it; it was tested by the round-1 referee's own implementation only (21,000
  instances for the three extensions together). And that the thesis's model is exactly
  "restricted cells" rests on the AI reading of the Japanese rule. Issue D3 (minor): write
  "the algorithm of Section 4 extends to restricted cells (Section 8; stated without proof,
  tested only by a referee's implementation), which would give polynomial time in n and m".
* "but not the bound O(m log n)": right and honest (Section 8 lists the extension of
  Section 5 to restricted cells as open).

### 2(d) Section 7, the reworded sentences

| Sentence | Finding |
|---|---|
| "with the bits of n repeated in every column and a mark at the end of each column" | Right; the round-2 reviewer's program has the mark |
| "(12,800 instances with bases 2 to 40 and levels 1 to 3, level 3 only up to base 12; 9,500 of them compared with the definition and 3,300 with the program of Section 4; no mismatch)" | Sums right (`round2/priorwork_report.md` lines 254 to 257). Two things the sentence still hides (D11, wording): the comparisons with the definition are for bases 2 to 9 only (bases 10 to 40 only against the project's own program), and 5,000 of the 9,500 are from an earlier run of the reviewer's program that ended in a crash of its level-3 code (`priorwork_bitserial_output_run1_partial.txt`); with the final program the definition was compared on 4,500 instances, bases 2 to 5 |
| "The classical theorem is effective, so it also yields an algorithm and a bound; what it does not give without further work is the concrete machines of Section 4, the bounds for k = 2 and 3, or the treatment of large bases by intervals" | Accurate and not stronger than shown |
| "The case k = 2 ... follows from the completeness of EXISTS EXISTS! 3SAT ...; the paper proves its theorem without this reference" | Accurate (as far as the records in `novelty_check.md` go; compendium and Marx not opened by me, U5) |
| "the thesis (its Section 5.3) already suggests that the double restoration can be seen as such a problem" | The extracted thesis text has, in 5.3: "2重虫食い算は，そのルールから虫食い算のFCP 版として扱える可能性がある" (lines 947 to 948 of the .txt). "suggests that it can perhaps be treated as" would be closer than "can be seen as". Wording at most; AI reading of extracted Japanese |

### 2(e) Changed sentences of Sections 1, 2, 6 (and the Status paragraph)

| Where | Sentence | Finding |
|---|---|---|
| Status | "Three rounds of review by AI agents (six adversarial referees and a literature check) found no error in the proofs or in the programs" | Count right (1 + 3 + 2 referees, one literature check). "or in the programs" is too strong and contradicts Section 10 of the same note: round 2 found "a crash of the code for bases from 2^1024 on, quadratic bookkeeping in the code, and no filling returned at level 1", round 3 unchecked input. These were errors in the programs. What is true: no referee found a wrong answer of a program. v0.3 said "no error in the proofs", a wording the round-2 audit had asked for. **Issue D0 (minor)** |
| Status | "compared with the definition on all instances of several small families and on large random samples" | Accurate (replaces "every small instance") |
| Status | "The corrections made after the last round were tested but not reviewed again" | Accurate until this report |
| 1 | "the thesis of one of its authors states O(m log n) and the report of three of them linear time in m" | Accurate (round-3 check of the Japanese) |
| 2, fourth bullet | "explicit algorithms, an explicit bound for the algorithm of Section 4 (72 n^3 m for k = 2), a treatment of large bases with at most 469 pieces per column, programs, and tests" | Accurate. (72 n^3 m is the bound of 4.4 up to the O: C_2 = 72, m + 1 columns) |
| 2, heading | "Two limits." | Now followed by three bullets. **Issue D1 (wording)** |
| 2, new limit | "The programs are practical up to level 3. From level 4 on they are fast only when few columns have a blank of the top level; otherwise the number of states they keep grows into the thousands and beyond (Section 8)." | Stronger than what is measured, in two ways. (i) Measured are two extremes: families with few top-level blanks and the family in which EVERY column has one. "only when few ... otherwise ..." asserts a dichotomy. The round-3 referee's own run with random levels and no forced top-level blank (`code_logs/code_perf3_d.log`, base 10^18, up to 200 columns, 40 instances per size) has many top-level blanks and sets of at most 55 at level 4 and 152 at level 5. (ii) "practical up to level 3" is about the number of states; the program of Section 4 remains limited by n^3 at every level. **Issue D2 (wording)**: "when every column has a blank of the top level, the number of states grows into the thousands and beyond". The same dichotomy is in Section 8 ("from level 4 on only for instances with few blanks of the top level; for the others ...") and in the README |
| 6, first paragraph | "I believe that the results they are meant to prove are true, at least in the paper's model (Section 6.3)" | Accurate |
| 6.3, first paragraph | "four sets have more than one column: ... 14,186 random instances and 14,424 erased additions" | The two random sets have 1 to 4 columns (`crosscheck.py` line 48), so they also contain one-column instances. "four sets contain instances with more than one column". **Issue D10 (wording)**. Numbers: check 3 |
| 6.3, third paragraph | "The counting argument that is needed is in the earlier thesis, and the result is stated in the earlier report" | Accurate |
| 6.3, fourth paragraph | "I believe the statements themselves hold in the paper's model: ... (Theorem A with k = 2, which no human has checked)" | Accurate. Next sentence: 2(c), D3 |
| 5, notation line | "from Section 5.2 on, b is a value of a behaviour (in 5.1 it is still a digit), and in Lemma 5 and its proof t is an integer, not the top cell" | Accurate (in 5.1 "e = -t" is the top cell) |
| 5.5, step 1 and parenthesis | see check 1 (T9, C3) | Accurate |

## Check 3. Numbers of the changed passages (Sections 6.3, 8, 9, 10)

Method: every number read off the evidence file or log named; sums and percentages recomputed
by a short program from the files; the round-3 logs summed again from `code_logs/`.

| Where | Statement | Source | Result |
|---|---|---|---|
| 6.3 | 8,192; 31,250; 14,186; 14,424 | `exhaustive_small.txt`, `crosscheck.txt`, `crosscheck_planted.txt` | equal |
| 6.3 | paper's algorithm: 106, 306, 159, 302 wrong "yes"; never a wrong "no" | same | equal |
| 6.3 | "1.0 to 2.1 percent" | 1.294, 0.979, 1.121, 2.094 percent | equal (0.979 rounded to 1.0) |
| 6.3 | thesis algorithm: 18 and 795; 54 and 1,248; 46 and 493; 89 and 510 | same | equal |
| 6.3 | new numbers for base 3 with two columns (31,250; 306 / 0; 54 / 1,248) | also `round3/text_counts_6_3_output.txt`, a count that does not import `bookworm/` (written in round 3, before the family was added to the project's script) | equal: confirmed by an independent program |
| 6.3 | five one-column families, 1,746 instances, paper 0 errors, thesis 30 wrong "no" | 128 + 250 + 432 + 686 + 250; 7 + 6 + 6 + 6 + 5; thesis wrong "yes" there: 0 | equal |
| 8 | at most 35; 36, 153, 79 (Part 5, at most 12 columns) | `crosscheck.txt` 16, `crosscheck_planted.txt` 19, `fast_crosscheck.txt` Part 2: 19, Part 3: 35, Part 5: 36 / 153 / 79; `scaling.txt` 16 | equal |
| 8 | referee's larger sample: 37, 313, 944 | `code_logs/code_random_huge.log` (widest per level) | equal |
| 8 | level 2: 6; level 3: at most 54, up to 4,000 columns | `state_growth.txt` | equal |
| 8 | level 4: 30 to 230 at 125 columns; 2,190 to 4,329 at 4,000 columns | 128, 142, 230 and 30, 42, 142; 3,075, 3,698, 4,300 and 2,190, 2,436, 4,329 | equal |
| 8 | "time per column grows about tenfold over that range" | slowest instance: 292 -> 2,582 microseconds (8.8 times) in base 10; 239 -> 3,594 (15 times) in base 10^18 | acceptable as "about" |
| 8 | 10 s and 14 s | 10.33 s, 14.38 s | equal |
| 8 | level 5: 34,562 at 250 columns, 158,949 at 500 columns; 36 s and 166 s | 34,562 is base 10 (36.42 s); 158,949 is base 10^18 (165.66 s) | equal, but the two numbers come from different bases; base 10 was not run at 500 columns and base 10^18 reached only 7,944 at 250 (D6, wording) |
| 8 | referee: 7,237 and 13,008 at 16,000 columns, 2.2 GB | `code_perf4_k4.log` (7,237); `code_perf3_bc.log` (13,008; peak 2,171.7 MB) | equal |
| 9, row 1 | four malformed inputs | `smoke.py`, `smoke.txt` | equal |
| 9, row 2 | 208,680; 160,000; 9, 13, 17, 21, 25, 27, 29, 29; 3,480 | `fast_unit.txt`; from the loops: 188 x 37 x 6 x 5; 125 x 4 x 320; 3 x (8 + 27 + 125 + 1,000) | equal |
| 9, row 3 | 184,820 instances; 208,116 fillings | sum over the 21 lines of `exhaustive_small.txt`; 208,116 = 2 x 104,058 yes-answers; the 19 old families sum to 110,032 | equal |
| 9, Part 4 row | "under 0.1 s per instance" | largest 0.077 s | equal |
| 9, scaling row | "under 1 s for 1,600 columns at level 2"; never above 16 | 0.758 s; 16 | equal |
| 9, new row | level 2: 6; level 3: at most 54; level 4: up to 4,329 at 4,000 columns (14 s); level 5: up to 158,949 at 500 columns (166 s) | `state_growth.txt` | equal. The row's description "125 to 4,000 columns, levels 2 to 5" is not true for level 5, which stops at 250 columns (base 10) and 500 (base 10^18) (D5, wording) |
| 9, planted row | 22 = 20 + 2; `fast_unit.py` 20 (not O3, O4); `exhaustive_small.py` 20 (not D6, D8); `smoke.py` 15; control passes | `planted_errors.txt`, counted again from the table lines | equal |
| 9, planted row | "three of these changes passed both `smoke.py` and the whole exhaustive run" before the extension | round-3 text report: D6, D7, D8 | equal. Now two still do (D6, D8); the row says so in other words |
| 9, "do not cover" | audit: at most three blanks, bases up to 300 | `round2/audit_report.md` line 194 (family E, 5,000 instances) | equal |
| 9, "do not cover" | 14,000 instances at levels 6 and 7 | `code_level67.log`: 4,000 + 4,000 + 3,000 + 3,000 | equal |
| 10 | "a few of the 47 points" | 13 + 17 + 17 rows in round-3 check 1 | equal |
| 10 | 232 s; 1.4 s after the fix | `code_perf2.log`: 232.597 s. After the fix the referee measured 1.488 s (`code_perf3_a.log`); 1.4 s is the author's own figure, kept from v0.3 | first equal; second not in any log I can see (D14, wording: "about 1.5 s") |
| 10, code referee | 3,060,065 in 45 families; 1,285,125 run again; 152,000 random in five kinds; bases 11 to 80; above 2^2000; 14,000; 2n + 1 | `code_exhaustive.log` (45 lines, sum 3,060,065), `code_exhaustive_rerun.log` (20 lines, sum 1,285,125), the five `code_random_*.log` (sum 152,000; 80,824 yes), `code_level67.log`, `code_sizes.log` via the report | equal |
| 10, code referee | quoted verdict "Correct with minor fixes." | the report's line is "Verdict for this lens: **correct, with minor fixes to the text**" | meaning equal, quotation not verbatim (D8, wording). The text referee's verdict is verbatim |
| 10, text referee | 47 points; 20 minor or wording points; 20 planted changes, three passed | round-3 text report (10 minor + 10 labelled wording points, plus three collective rows) | equal |
| 10, v0.4 | 152,000; 1,285,125; 14,000, no disagreement | sums of the logs in `referee_tests_rerun/` | equal |

### The author's rerun of the round-3 code referee's tests

`diff` of each file in `evidence/bookworm/referee_tests_rerun/` with the referee's log in
`round3/code_logs/`:

| File | Difference |
|---|---|
| `exhaustive_rerun.log` | 4 lines, only the "time Ns" field |
| `random_mid.log`, `random_affine.log` | 1 line each, only the time |
| `random_small.log`, `random_huge.log`, `random_level1.log`, `level67.log` | none at all, timing included (times are whole seconds) |
| `static_probe.log` | first 37 lines equal. Then the referee's log has "blank of level 2 with k = 1: AssertionError (as documented)" and "PROBLEMS: 0"; the rerun has a traceback ending in "ValueError: a blank has level 2, above k = 1" |

So the claim of Section 10 holds. Two remarks.

* Because four files are byte-identical with the referee's logs, I ran these tests myself on
  the final programs (`code_test_random.py small 1000`, `huge 1000`, `level1 5000`,
  `code_test_level67.py`, `code_static_probe.py`; outputs `diff_rerun_referee_*.log`): 88,000
  random instances and 14,000 at levels 6 and 7. My outputs equal the author's files line by
  line (one time differs by a second; the probe ends in the same traceback). Whole-second
  timings repeat, so identical files are not a sign of copying.
* The probe does not "expect another error" and go on: it stops with an uncaught exception, so
  its closing line "PROBLEMS: 0" is never printed in the rerun. Nothing is lost (the probe
  prints each problem when it occurs, none was printed, and the refused call is its last
  test), but "the outputs equal the referee's logs line by line" needs this reading. Not an
  issue.
* Not rerun by me: `random_mid`, `random_affine`, `exhaustive_rerun` (U2).

Result of check 3: no number disagrees with its source. Wording points D5, D6, D8, D14.

## Check 4. Programs

### 4(a) `check_instance`

Read (`restoration.py` lines 62 to 84) and probed (`diff_check_instance.py`, output
`diff_check_instance_output.txt`).

* Called first by `brute_force`, `solve`, `exactly_one_statement`, `has_unique_solution`
  (with k = 1), `solve_fast`, `exactly_one_fast`; reached through them by `decide`,
  `decide_fast`, `has_unique_solution_fast`. No `assert` is left on these paths as input
  validation, so `python3 -O` changes nothing (`smoke.py` also passes under `-O`).
* Refused with ValueError on all nine of these entry points: blank above k (also in the top
  cell), written digit >= base or negative (also in the top cell), base 1, base given as float
  or bool, digit given as float, blank of level 0, a column with two or four cells, an unknown
  kind of cell, an instance with two parts; and k = 0 or a float k on the seven that take k.
* Can it reject a well-formed instance? Not found: 20,000 random well-formed instances (bases 2
  to 10^18, 0 to 3 columns, levels up to 4) and special cases (no column; top a blank; k above
  the largest level; top written 2; base 2^2000 + 1; integers of a subclass of int) all pass.
  One limit: integers must be Python `int` (or a subclass); `numpy.int64` digits would be
  refused. Not relevant for the project's scripts.
* Can a malformed instance get through? Yes, in one corner. The check looks at `c[0]` and `c[1]`
  of a cell and not at the cell as a whole, while the solvers find blanks by `c == ("b", level)`.
  - A cell with a third component, `("b", 1, "x")`, passes the check; `solve_fast` then treats
    the cell as contributing nothing. Example: base 10, column (`("b", 1, "x")`, 1, 3), top 0,
    k = 1: `brute_force` True, `solve_fast` (False, None), `solve` KeyError. A silent wrong
    answer on malformed input.
  - A cell given as a list, `["b", 1]` (what a JSON file would give): the check passes,
    `brute_force` answers, `solve` raises KeyError and `solve_fast` TypeError (unhashable).
    Not answered wrongly, but not "refused with ValueError" either. A written digit given as
    `["d", 1]`: `brute_force` and `solve` answer, `solve_fast` raises TypeError.
  - `("d",)` and a cell that is an int: IndexError / TypeError from inside the check.
  - A digit given as `True`: accepted as 1 (harmless).
  The three classes that the note names (base below 2, digit outside the base, blank above k)
  are refused on every path, so the sentence in Section 9 is true. Issue D9 (minor, code):
  add to `check_instance` that every cell is a tuple of length 2.
* Public functions that do NOT call `check_instance`: `brute_exactly_one`, `count_solutions`,
  `is_valid`, `printed_level2`, `thesis_level2`, `fill`, `parse`, and the classes `Tower` and
  `Fast` when used directly. Observed on malformed input: `printed_level2` and `thesis_level2`
  answer for a digit outside the base and for base 1, and raise KeyError for a blank of level
  3; `count_solutions` answers or raises IndexError; `brute_exactly_one` answers. The note
  speaks of "both solvers", which is accurate; `smoke.py` says "every solver", which is also
  accurate for the five functions it lists. The scripts only pass well-formed instances to
  the unchecked functions.

### 4(b) `fast_unit.py` and `exhaustive_small.py` against the table of Section 9

Both scripts read in full and run (below).

* `fast_unit.py`, row 2. Part 1: `capped_hits` against enumeration, bases 2 to 6, the six
  possible shapes of blank cells, finite and infinite ends: as the row says. Part 2: the
  pieces come from `Fast(inst, level + 1).profile(col)`, the function `solve_fast` and
  `exactly_one_fast` use, for all 125 patterns (written / levels 1 to 4), levels 1 to 4, bases
  2 to 9, every x in [-3n-3, 3n+3]; the definition is computed with `MY_SIGN`, written in the
  test; nothing but `capped_hits`, `value_at` and `Fast` is imported. Also the level-1 profile
  of a level-1 solver. Part 3: k0 against a + b - s on 3,480 columns. As the row says.
  Not tested there, and not claimed: `_digits_for`, `Fast.apply` (the maps T_j) and steps 2 and
  3 of `solve_fast`; that is why O3 and O4 pass this script.
* `exhaustive_small.py`, row 3. Families, top cells, both algorithms against `brute_force`,
  and for every yes-answer the filling of each algorithm checked by `is_valid` (k = 1) or
  `brute_exactly_one(inst, k - 1, filling)`; a filling returned with a no-answer is counted as
  a mismatch. As the row says. One gap in what "checked against the definition" means:
  `restoration.is_valid` does not check that the digits of a filling are digits of the base.
  Example: base 10, one column (blank, 1, 1), top 1: `is_valid` accepts the filling {blank: 10}
  ("10 + 1 = 11"). The same holds for the filling checks of `crosscheck.py` and
  `smoke.py`. I checked the range myself (`diff_check4_filling_ranges.py`): on all 184,820
  instances the 208,116 fillings assign exactly the level-k blanks and only integers in
  0..n-1. So no defect of the solvers; issue D17 (minor, code): let `is_valid` refuse digits
  outside 0..n-1, or check the range in the scripts.

Runs (Python 3.13.1, `-B` so that nothing is written under `bookworm/`):

| Script | Exit | Compared with | Result |
|---|---|---|---|
| `bookworm/tests/smoke.py` | 0, ALL PASS | `evidence/bookworm/smoke.txt` | identical |
| `bookworm/tests/fast_unit.py` | 0, ALL PASS | `evidence/bookworm/fast_unit.txt` | identical |
| `bookworm/experiments/exhaustive_small.py` | 0 | `evidence/bookworm/exhaustive_small.txt` | identical except the time in the last line (32 s against 34 s) |

Outputs: `diff_rerun_smoke.txt`, `diff_rerun_fast_unit.txt`, `diff_rerun_exhaustive_small.txt`.

### 4(c) `planted_errors.py`

* Mechanics. Each change is applied to a copy of the whole folder in a temporary directory;
  `assert text.count(old) == 1` makes sure the edit is applied exactly once; the three scripts
  are run with the temporary directory as working directory, and each script puts that
  directory first on `sys.path`, so the changed `fast.py` is the one imported (the changes
  being noticed at all confirms it). "Noticed" = non-zero exit code or a line with MISMATCH;
  "NOT noticed" needs the pass mark in the output; anything else is "unclear" (none). Judged
  correctly. The control M0 goes through the same copy with no edit and passes all three, so
  a "stops" is not an artefact of the copy. Meaningful. No time limit per script (a change
  that made a script hang would hang the run; none does).
* Do the 22 changes make `fast.py` wrong? Tested by me with the edits imported from the script
  and applied in memory (`diff_check4_mutants.py`, output `diff_check4_mutants_output.txt`):
  36,547 small instances against the definition and 12,000 random instances with bases 5 to
  10^18 against the unchanged program.
  - 21 of the 22 give wrong answers (and most also wrong fillings). D6: 0 of the small, 4 of
    the random instances; D8: 0 and 114. Both confirmed against programs that are not
    `fast.py` (`diff_check4_d6_d8_a1_a2.py`): for D8, base 5 with two columns
    ((1, 4, B2), (B2, B1, B4)), top 0, level 4: the definition says yes, D8 says no. For D6,
    base 5 with three columns ((B1, B2, B4), (B3, B2, B3), (3, 3, B2)), top B3, level 4: the
    definition and `restoration.solve` say no, D6 says yes.
  - **D11** ("'no carry pair' is counted at level 1") gave no wrong answer and no wrong filling
    on any of the 48,547 instances: it crashes (TypeError) on 16,066 of the small and 11,934 of
    the random ones and is right on the rest. It makes the program unusable, and every script
    notices it at once, but the docstring's "Each of these 22 changes makes fast.py give a
    wrong answer or a wrong filling on some instance" is not what happens for it. Issue D16
    (wording): "a wrong answer, a wrong filling or a crash".
  - A1, concrete instance: base 2, one column 0 + 1 = 0, top 0, no blank, level 2. No valid
    filling (0 + 1 = 1), so the answer is no; with A1 the program answers (True, {}).
  - A2, concrete instance: base 3, one column 0 + 1 = _, top 0, level 2. Exactly one solution
    (the blank is 1), so the answer is yes; with A2 the program answers (False, None).
    (A2 needs base 3 or more: for base 2 the single hit always lies at an end of the range.)
* C3a and C3b. By argument: a count capped at 3 has the same "is 0" and "is 1" as the count
  capped at 2, both `apply` at the level below and `_accepting` cap at 2 again, and splitting
  one behaviour (or state) into several that differ only in a 2 against a 3 leaves every sum
  that is formed afterwards unchanged after capping. So no answer and no filling changes.
  By program: 0 differences in answers and 0 wrong fillings on the same 48,547 instances for
  both. Harmless, as the script says. (`fast_unit.py` reports C3a, because the stored
  behaviour then differs from the definition; that is in the output file and not in the note,
  which is fine.)
* Wording of the row in Section 9: "22 single-line changes": nine of them change or remove
  two lines (W1, W4, O2, D1, D2, D4, D5, D9, D10); each is still one small change. "(not the two changes
  outside the code of Lemmas 5 and 6)": W5 (the sign constant) and O1 (the four special
  values) are also outside that code and are noticed; what the unit test does not reach is
  step 2 of the algorithm in `solve_fast`. Both wording (part of D16).
* What the output shows and the note says: D6 and D8 still pass `smoke.py` and all 184,820
  exhaustive instances. They are not rare faults: with my generator D8 was wrong on 3 of 180
  and D6 on 3 of 1,786 random instances with bases 3 to 7 and 2 to 4 columns. The sentence
  "the exhaustive run alone would miss some faults" is therefore needed and correct.

### 4(d) `state_growth.py`

Read in full. It builds a correct addition, turns one cell per column (random position) into
a level-k blank and each other cell into a blank of a random level 1..k with probability 1/2,
keeps the top cell written, solves three instances per size with `solve_fast` and prints the
three values of `widest_reachable_set` (the largest |R_i| over all columns, boundary column
included) and the longest of the three times (solver only). Sizes 125 to 4,000 by doubling;
a level stops after a size whose slowest instance took more than 20 s. One generator seeded
with 2026 for the whole run, so the output is reproducible only as a whole. This is what
Section 8 describes ("one level-k blank" means at least one: the other cells may also get
level k). The output file has the form the script prints, and the stop lines for level 5 are
there. Not rerun (as instructed). Wording points D5 and D6 in check 3.

## Check 5. README.md section and the last entry of AI_USE_LOG.md

Every statement compared with note v0.4 and the evidence files.

### README.md, section 'Level-k "bookworm" addition puzzles are in P for every fixed k'

| Statement | Finding |
|---|---|
| heading "... are in P for every fixed k" | agrees with the note (R3 done) |
| "all 184,820 instances of several small families and on 130,000 random ones" | equal (65,000 + 65,000) |
| "also agrees with the definition on 32,500 more random instances, with the first algorithm on 4,900 instances with bases 11 to 60, and with a reviewer's own implementation of it on 8,500 instances with bases up to above 2^1100. 0 mismatches" | equal to `fast_crosscheck.txt` (R1 done) |
| "Three rounds of AI review (6 referees and a literature check) found no error in the proofs or the programs" | count right; "or the programs" claims more than the reviews found: D0 |
| "their corrections are in version 0.4, and the corrections made after the last round were tested but not reviewed again" | agrees |
| "On the four sets of level-2 test instances with more than one column, the paper's algorithm says 'yes' wrongly on 1.0 to 2.1 percent and never says 'no' wrongly; the thesis algorithm errs both ways" | numbers equal; "with more than one column": D10 |
| "The published theorems are believed true (the note proves level 2 in the paper's model)" | agrees (R2 done) |
| "Level 1 with counting is in a 2024 report by three of the paper's authors and in a 2025 thesis by one of them" | agrees (R6 done) |
| "New are the explicit algorithms, the bound for the simpler one, the treatment of large bases, the programs and tests, and the flaws in the printed algorithms" | agrees with Section 2 |
| "The programs are fast up to level 3. From level 4 on they are fast only when few columns have a blank of the top level; otherwise the number of states grows into the thousands and beyond (a reviewer's finding, reproduced by `state_growth.py`)" | same over-sharp dichotomy as in the note: D2. "fast" for the first program holds only for small bases |
| "No answer and no erratum found on 24 Nov 2026; the authors have not been asked" | agrees |
| "Reviewers' reports ... (three rounds) ... with `round2/` and `round3/`" | agrees |
| commands and durations: 35 s; 5 min; 4 min; 11 min | `exhaustive_small.txt` 34 s; `crosscheck.txt` 315 s; `crosscheck_planted.txt` 234 s; `fast_crosscheck.txt` 674 s: agree |
| "`planted_errors.py` ... (5 min)", "`state_growth.py` ... (6 min, up to 2 GB of memory)" | the outputs record no total time and no memory; plausible (25 runs of about 40 s on 4 jobs; the slowest instances of `state_growth.txt` add up to about 5 min), not verified (U3) |
| "22 deliberate bugs: which test notices which" | agrees |

### AI_USE_LOG.md, entry "19-25 November 2026"

| Statement | Finding |
|---|---|
| "A literature-check agent then found earlier texts by some of the paper's authors that state bounds in the number of digits of the base" | only the thesis does (O(m log n)); the 2024 report states linear time in m. The note was corrected on exactly this point (T1); the log now has it in other words. D15 (wording) |
| "Claude added a second algorithm ... also works for bases with more than a thousand bits" | agrees (2^1100 + 1 in the evidence, 2^2000 by a referee) |
| "The first referee, whose report came in shortly afterwards, asked for the same improvement" | consistent with the file times reported in round 3; not verifiable (U6) |
| "Two claims of earlier versions ... Version 0.1 ... Version 0.2 ..." | agrees (L2 done) |
| "What is new ... the explicit algorithms, the bound for the simpler one, the treatment of large bases, the programs and tests, and the errors in the two printed algorithms" | agrees |
| Observations: "the planted-error table, the sizes of the state sets" | both are program outputs in `evidence/bookworm/` |
| "mostly only bibliographic records or abstracts ... (one lemma was read in a preprint, one entry in a compendium)" | agrees with the reference list (L8 done) |
| "all 184,820 instances ... and 130,000 random instances, and 32,500 more ... every filling returned with a 'yes' was checked against the definition (208,116 and 185,468 fillings)" | equal: 185,468 = 55,438 + 109,420 + 20,610. With the reservation of D17 (the check does not include the range of the digits; I checked the range for the 208,116) |
| "the two algorithms against each other (4,900 instances, fillings checked with the first algorithm), ... a reviewer's own implementation of it (8,500 instances ..., each program's filling checked by the other)" | agrees (at level 1 the 4,900 are checked by the rules) |
| "None found an error in a proof or a wrong answer of a program" | accurate; this is the wording the note and the README should use (D0) |
| "mistakes in the text and the code, corrected in versions 0.3 and 0.4: ... a crash of the program for bases from 2^1024 on, slow bookkeeping (twice), a missing output at level 1, missing checks of the input, ..." | agrees with Section 10 |
| "about 3.2 million instances (3,060,065 enumerated exhaustively, 166,000 random)" | equal (152,000 + 14,000) |
| "ran that referee's test programs again on 1.45 million of these instances; the outputs equal the referee's logs apart from timings and one intended change of an error message" | equal (1,285,125 + 152,000 + 14,000 = 1,451,125); see check 3 |
| "22 deliberate one-line bugs, 20 of them designed by a referee. Each is noticed by at least one of the three test scripts, but not by every script: the hand-checkable test notices 15, the unit test 20, the exhaustive run 20. Before the scripts were extended on the referee's advice, three bugs passed the exhaustive run" | equal to `planted_errors.txt` and the round-3 report. Not said: two of the three still pass the exhaustive run; the figure 20 of 22 implies it. One of the 22 (D11) is a crash, not a wrong answer (D16) |
| "For bases above 60 with more than a few blanks, no program that follows the definition can run, so the check there is one implementation of the second algorithm against another" | first half right (L3 done). Second half leaves out that the round-3 referee compared with a digit-trying program for bases up to 80 (D7) |
| "The first run of review round 3 was cut off ... before the referees had written anything down" | agrees with the note |
| "A referee found instances with 500 columns at level 5 that need tens of thousands of states and minutes of time" | the referee's instance: 47,782 states and 35 s (`code_perf4_k5.log`). "Minutes" is the author's own run (158,949 states, 166 s). D15 (wording) |
| "the programs are practical up to level 3" | as in the note (D2) |
| "The corrections made after review round 3 (version 0.4 of the note and the last changes to the test scripts) were tested but not reviewed again" | says less than was changed: `restoration.py` and `fast.py` were changed too (`check_instance`). Until this report, accurate in substance |

Result of check 5: no statement disagrees with the evidence in a number. Statements that claim
more than was done or found: D0 (README). Inexact: D2, D7, D10, D15.

## Verdict

**Correct with minor fixes.** The changes from version 0.3 to version 0.4 contain no error in
mathematics and no wrong number.

* The new induction of Section 5.4 is correct in every step, including j = 1, and was
  confirmed from the definition (3,750 cases, where it is sharp) and on the program.
* The "possible remedy" of Section 8 is true as stated: the four states are closed under every
  behaviour and never accepting, 6 is the exact number of classes, and merging them changes no
  answer at any level k >= 2 (argument, and 175,345 instances against the definition). In a
  small experiment of mine it also works: at level 4 with 1,000 columns the largest set fell
  from 625 to 1,772 elements to 54.
* Every number in the changed passages equals its source. The three scripts I was asked to
  run reproduce their evidence files; four of the referee's tests, rerun by me on the final
  programs, reproduce the logs.
* All 22 planted changes break the program on the current code (21 with wrong answers, one
  with crashes only); A1 and A2 confirmed on a one-column instance each; C3a and C3b are
  harmless.
* All round-3 points are dealt with or openly declined.

What is left is small: one sentence of the Status paragraph (and of the README) that says more
than the reviews found, one sentence of 6.3 that presents an unproved extension as a result,
two small gaps in the programs' checks, and wording.

## All issues, by severity

None fatal, none major.

Minor:

| # | Where | Issue | Suggested fix |
|---|---|---|---|
| D0 | note, Status paragraph; README, first row of the table | "found no error in the proofs or in the programs". Section 10 of the same note lists errors in the programs found by the reviews: a crash for bases from 2^1024 on, quadratic bookkeeping (twice), no filling at level 1, unchecked input. v0.3 had "no error in the proofs", a wording the round-2 audit had asked for | "found no error in the proofs and no wrong answer of a program" (as AI_USE_LOG.md has it) |
| D3 | note, Section 6.3, fourth paragraph | "this note gives polynomial time in n and m through the algorithm of Section 4 with restricted cells (Section 8)". Section 8 has one sentence on restricted cells, without proof; no theorem states it; the project's programs do not implement it; only a referee's own implementation was tested. That the thesis's rule is a case of "restricted cells" rests on an AI reading of the Japanese | "the algorithm of Section 4 extends to restricted cells (Section 8; stated without a written proof, tested only by a referee's implementation), which would give polynomial time in n and m" |
| D9 | `bookworm/restoration.py`, `check_instance` (lines 71 to 84) | the shape of a cell is not checked. `("b", 1, "x")` passes and `solve_fast` then answers wrongly without an error (base 10, column (`("b", 1, "x")`, 1, 3), top 0, k = 1: `brute_force` True, `solve_fast` (False, None)); a cell given as a list passes the check and then raises KeyError or TypeError | in the loop: `if not (isinstance(c, tuple) and len(c) == 2): raise ValueError(...)`; one more case in `smoke.py` |
| D17 | `bookworm/restoration.py`, `is_valid` (line 87); note Section 9 rows 3 to 6 ("checked against the definition") | `is_valid` does not check that the digits of a filling lie in 0..n-1 (it accepts 10 for a blank in base 10 when the carries fit). So the filling checks of `exhaustive_small.py`, `crosscheck.py` and `smoke.py` do not cover the range of the digits. No fault found: on the 184,820 exhaustive instances all 208,116 fillings are in range and assign exactly the level-k blanks (`diff_check4_filling_ranges.py`) | refuse digits outside 0..n-1 in `is_valid`, or check the range in the scripts |

Wording:

| # | Where | Issue |
|---|---|---|
| D1 | note, Section 2 | "Two limits." is followed by three bullets |
| D2 | note, Section 2 (new limit), Section 8 ("from level 4 on only for instances with few blanks of the top level; for the others ..."); README "Limits in practice"; AI log | a dichotomy that was not measured. Measured: families with few top-level blanks, and the family in which every column has one. The referee's run with random levels (`code_perf3_d.log`, up to 200 columns, about four columns in ten with a top-level blank) stays at 55 (level 4) and 152 (level 5). Say "when every column has a blank of the top level". "practical / fast up to level 3" is about the number of states; the first program is still limited by n^3 |
| D4 | note, Section 5.4 | the induction uses Dmax_j = Dmax_{j-1} + dmax of level j without saying so, and does not say that for j = 1 the constant value is the zero function ("none" is not counted). Both are immediate |
| D5 | note, Section 9, row `state_growth.py` | "125 to 4,000 columns, levels 2 to 5": level 5 was run up to 250 columns (base 10) and 500 (base 10^18) only |
| D6 | note, Section 8 | "At level 5 it reached 34,562 elements for 250 columns and 158,949 for 500 columns": the first number is base 10, the second base 10^18 (which had 7,944 at 250 columns); base 10 was not run at 500 |
| D7 | note, Section 9, "What the checks do not cover"; AI log, "What failed" | "no program that follows the definition or tries all digits can run" above base 60: the round-3 code referee compared with a digit-trying program on 20,000 instances with bases 11 to 80 and up to 5 columns, as Section 10 of the note itself reports. True is: no program that follows the definition can run there with many blanks, and no digit-trying program once a column has three blanks or the base is much larger |
| D8 | note, Section 10, round-3 table, first row | the verdict in quotation marks, "Correct with minor fixes.", is "correct, with minor fixes to the text" in `round3/code_report.md` |
| D10 | note, Section 6.3, first paragraph; README | "four sets have more than one column": the two random sets have 1 to 4 columns |
| D11 | note, Section 7, second bullet | "(12,800 instances ...; 9,500 of them compared with the definition ...)": against the definition only bases 2 to 9, and 5,000 of the 9,500 come from an earlier run of the reviewer's program that stopped with a crash in its level-3 code; with the final program 4,500, bases 2 to 5 |
| D12 | note, Sections 4.2 / 8 and 5.4 / 8 | the new letters collide a little: h is the column index of Section 4.2, p the index of the pieces in Lemma 6 |
| D13 | note, Section 10, after the round-2 table | "corrected only in part (wording); these are corrected in version 0.4": two of the remainders were rated minor (T2, T4), and T6 is still only partly corrected, as "Not taken up" says a few lines below |
| D14 | note, Section 10, round 3 | "1.4 s after the fix": the referee's log has 1.488 s; no log has 1.4 s |
| D15 | AI_USE_LOG.md | "earlier texts by some of the paper's authors that state bounds in the number of digits of the base" (only the thesis does); "A referee found instances with 500 columns at level 5 that need tens of thousands of states and minutes of time" (the referee's took 35 s; minutes is the author's own run) |
| D16 | `bookworm/experiments/planted_errors.py`, docstring; note Section 9, last row | "Each of these 22 changes makes fast.py give a wrong answer or a wrong filling": D11 only makes it crash (TypeError), on 28,000 of 48,547 instances tried, with right answers on the rest. "single-line": nine changes touch two lines. "not the two changes outside the code of Lemmas 5 and 6": W5 and O1 are outside it too and are noticed; the unit test does not reach step 2 of the algorithm |
| D18 | note, Section 8, remedy | "(sums of products of numbers from {0, 2} ...)": one factor, the count of the behaviour, can be 1; what is used is that every term is a multiple of a counter. And the merge is for k >= 2 only (at k = 1 the answer reads "component 0 is not 0") |

Suggestions, not issues:

* Section 8 could report the remedy as tried (my small experiment above; `diff_check2_remedy.py`).
* `exhaustive_small.py` still misses D6 and D8; a family with two columns and base 5 at level 4
  is too large to enumerate, so the random runs stay the safeguard, as the note says.

## Unresolved (could not verify myself)

* U1. There is no copy of the v0.3 programs in the project, so the list of program changes
  was checked against the round-3 descriptions of the old code, not by a diff.
* U2. Not rerun (as instructed, or for time): `crosscheck.py`, `fast_crosscheck.py`,
  `scaling.py`, `planted_errors.py`, `state_growth.py`; of the referee's tests `random_mid`,
  `random_affine` and the exhaustive rerun. For these I compared outputs only.
* U3. README: the durations of `planted_errors.py` (5 min) and `state_growth.py` (6 min) and
  "up to 2 GB of memory" are not recorded in any output.
* U4. "All experiments of Section 9 were run again after the last change": all nine evidence
  files carry one modification time (copied together), so the time of each run cannot be
  established. The contents are consistent with the current scripts (three reproduced by me;
  the others equal the round-3 reruns in every count and differ in the timings).
* U5. The Japanese texts were not re-read beyond locating the sentence of thesis Section 5.3
  on FCP in the extracted text (AI reading). The Schaefer-Umans compendium and Marx's paper
  were not opened.
* U6. AI_USE_LOG.md: the order of events around the second algorithm (literature check,
  `fast.py`, first referee report) cannot be established from the files.
* U7. My test of the remedy: instances up to 1,000 columns (level 4) and 125 (level 5), three
  per size; nothing beyond.
* U8. Whether the full-size `crosscheck.py 20000` runs would notice D6 (open since round 3).
* U9. No human expert has read the note or this report.

## Checks performed

1. Completeness of the list of changes: the diff reproduced byte for byte; file times; evidence
   files against the round-3 reruns.
2. All 6 code points and all 23 rows of the round-3 text list against v0.4 (note, programs,
   README, log).
3. New mathematics: the induction of 5.4 by hand and by program (`diff_check2_induction.py`);
   the remedy of Section 8 by argument and by program (`diff_check2_remedy.py`); the sentence of
   6.3 on restricted cells; the reworded sentences of Section 7 against the round-2 output
   files and the thesis text; every changed sentence of the Status paragraph and of Sections
   1, 2, 5, 6.
4. Numbers of 6.3, 8, 9, 10 against the nine evidence files, the round-3 reports and logs
   (sums recomputed), and the eight files of `referee_tests_rerun/` (diff with the referee's
   logs); four of the referee's tests and the probe rerun by me.
5. Programs: `check_instance` read and probed (`diff_check_instance.py`); `fast_unit.py`,
   `exhaustive_small.py`, `planted_errors.py`, `state_growth.py` read against Section 9;
   `smoke.py`, `fast_unit.py`, `exhaustive_small.py` run and compared; all 24 planted changes
   applied in memory and tested (`diff_check4_mutants.py`, `diff_check4_d6_d8_a1_a2.py`);
   range and structure of all fillings of the exhaustive families
   (`diff_check4_filling_ranges.py`).
6. README section and the last entry of AI_USE_LOG.md, statement by statement.

## Files of this review (all in `research/bookworm/verification/round4/`)

`diff_report.md` (this file); `diff_check_instance.py`, `diff_check2_induction.py`,
`diff_check2_remedy.py`, `diff_check4_mutants.py`, `diff_check4_d6_d8_a1_a2.py`,
`diff_check4_filling_ranges.py`, each with `..._output.txt`; `diff_rerun_smoke.txt`,
`diff_rerun_fast_unit.txt`, `diff_rerun_exhaustive_small.txt`;
`diff_rerun_referee_small.log`, `..._huge.log`, `..._level1.log`, `..._level67.log`,
`..._probe.log`. Nothing outside this folder was written.
