# Round 2 audit: consistency and evidence (note v0.2)

Status of this report: FINAL (24 November 2026).

Lens: consistency and evidence audit of `research/bookworm/bookworm_in_p.md`, draft v0.2.
Auditor: adversarial AI reviewer (Claude). Not a human expert. Nothing in the note, under
`bookworm/` or in the round-1 files was edited (project scripts were run with `python3 -B`).
Everything written by this audit is `research/bookworm/verification/round2/audit_*`.

## Verdict

**Correct with minor fixes.** No number in the note disagrees with the evidence files, every
experiment reproduces, and 96,730 further instances of my own choosing agree with the
definition. I found no mathematical error within this lens. I did find statements about the
evidence that are false or inaccurate (issues 1 to 4), one claim of Theorem A that is neither
described in Section 5 nor implemented (issue 5), and smaller wording points.

Not covered by this lens and counted as unresolved: a full line-by-line proof check of
Section 5 (I read Lemmas 5 and 6 and the Corollary and found no error, but that is one reading).

## Issues

Severity: fatal / major / minor / wording. None is fatal or major.

| # | Severity | Location | Description | Suggested fix |
|---|---|---|---|---|
| 1 | minor | Section 5.4, last line ("In the experiments no column needed more than 21 pieces"); Section 9, row 2 ("at most 21 pieces per column") | False as a statement about the experiments. 21 is the maximum of `fast_unit.py`, which stops at base 5. Replaying the generators with the evidence seeds: 25 pieces occur at level 3 and 29 at level 4 in `crosscheck.py 20000 1` (260 instances above 21), `crosscheck.py 20000 7 planted` (263), `fast_crosscheck.py` Part 2 (18) and Part 3 (135). Smallest example: base 10, one column (level-2 blank, level-1 blank, level-3 blank), top a written 0, asked at level 4: 29 pieces. Over every column pattern the maximum is 9, 13, 17, 21, 25, 27 for bases 2 to 7 and 29 for every larger base I tried (8, 9, 10, 11, 16, 60, 1000, 10^9, 10^30). The bound 469 of Lemma 6 is not affected. | "at most 29 pieces (from base 8 on); 21 in the unit test, which stops at base 5". Record `max_pieces` in `crosscheck.py` and `fast_crosscheck.py` Parts 2 and 3. |
| 2 | minor | Section 8 ("in the experiments of Section 9 the sets R_i never had more than 19 elements") | False for `fast_crosscheck.py` Part 3, which does not record the size. Replay: 6 instances have a larger set, the largest is 25: base 22, columns (6, B2, B3), (B1, B1, B4), (B4, B2, B1), top a written 19, level 4 (Bj = blank of level j). `restoration.solve` itself reports 25 for this instance. 19 is correct for the two `crosscheck.py` runs and for Part 2; 16 for `scaling.py`. | "at most 19 where it was recorded (25 in the unrecorded Part 3)", or record it in `fast_crosscheck.py`. |
| 3 | minor | Section 9, row 6 ("against the definition (bases 2 to 10)"); docstring of `fast_crosscheck.py` ("bases 2-10") | Part 2 draws the base from `[2, 2, 3, 3, 4, 5, 10]`. Bases 6, 7, 8, 9 are never used (replayed counts: base 2: 10,249; 3: 10,159; 4: 4,594; 5: 4,198; 10: 3,300). This is round-1 issue 5 again; it was fixed in `crosscheck.py` and reintroduced in the new script. | "bases 2, 3, 4, 5 and 10", or draw uniformly. |
| 4 | wording | Section 9, row 6 ("15,007 returned fillings, all correct") | 13,649 of them (Part 2) are checked by the definition. The 1,358 of Part 3 are checked by `exactly_one_statement`, i.e. by the project's own Section 4 algorithm. No filling is returned or checked at level 1 in this script (the output says "checked: 0"). | Say which check applies to which part. |
| 5 | minor | Theorem A ("When the answer is yes, a suitable filling of the level-k blanks is returned", for every k >= 1); Section 5.5 | Section 5.5 describes the filling only through the sets R_i, which exist for k >= 2. For k = 1 nothing is said, and `solve_fast` returns `None` as filling when k = 1. So this clause of Theorem A is not proved and not tested for k = 1 by the digit-free algorithm (in `crosscheck.txt` the level-1 count 10,668 is one filling per yes-answer, from `solve` only; levels 2 to 4 have two). The fix is easy: per carry pair (c, c') keep one d = n c' - c - x_i in [L, U] and digits with that signed sum. | Add the sentence and implement it, or restrict the clause to k >= 2. |
| 6 | wording | Section 9, row 8 ("the first three scripts") | The published algorithms are run by `exhaustive_small.py` and by `crosscheck.py` in its two modes. The first three scripts of the table are `smoke.py`, `fast_unit.py` and `exhaustive_small.py`. | Name the scripts. |
| 7 | wording | Section 9, row 1 ("Hand-checkable puzzles (levels 1 to 3, the examples of Section 6)") | `smoke.py` contains one of the four examples of Section 6 (`10_ + 10_ = 2_0`). `10A + 10_ = 2__`, base-2 `01 + 0_ = __` and `10_ + 10_ = 200` are not in it; it calls neither `thesis_level2` nor `solve_fast`. I checked all four examples with my own evaluator: every statement of Sections 6.1 and 6.2 about them is true (see Section 5 below). | Add the three examples to `smoke.py`, or write "one example of Section 6". |
| 8 | wording | Status paragraph ("read by an adversarial AI referee, who found no error") | The referee's verdict was "Correct with minor fixes", with one issue rated major (uncited prior work by the paper's authors) and twelve minor or wording ones, three of them inaccurate descriptions of evidence. Section 10 reports this fairly; the status line does not. | "who found no error in the proofs". |
| 9 | wording | Theorem A and Section 5.5 ("O(C_k m) ... with C_k depending only on k"); Section 8 ("The constants C_k are therefore harmless for k = 2 and k = 3") | C_k is defined in Section 4.4 as k |Q_{k-1}| |Q_{k-2}|^2 (72 and 4,782,969; both recomputed, correct). Theorem A uses the same symbol, but the constant of Section 5 is a different one and is not computed; it contains factors up to 469 from Lemma 6. A reader will take 72 as the constant of Theorem A for k = 2. | Use another symbol in Theorem A, or state its constant. |
| 10 | wording | Lemma 6 ("at most 469 pieces"); Section 5.5 ("integers of absolute value at most 4n") | Both are valid and weaker than they could be. Observed maximum over all column patterns: 29 pieces (13, 25, 29 at levels 1, 2, 3, for bases from 8 on). Largest finite break point: exactly 2n for every base tried (2 to 11, 16, 60, 1000, 10^9, 10^30). | Optional: mention the observed values. |
| 11 | minor (code) | `bookworm/fast.py` line 26 (`INF = float("inf")`, "never rounds a finite value") | For bases above the float range the code stops with `OverflowError: int too large to convert to float`. Example: base 10^309, columns (B1, 5, B2), (n-1, B2, 0), (B2, B1, B3), top a written 1, level 3. Base 10^308 works. The theorem is not affected; the code is not an implementation for every n. | Use a sentinel that is not a float, or state the limit. |
| 12 | wording | Section 9, rows 4 and 7 | Row 4: "base uniform in 2..10" is true before the rejection step (n^blanks <= 60,000); among accepted instances base 2 occurs 8,706 times and base 10 5,610 times. Row 7: the "instances whose answer is known by construction" are all level-2 calls without a level-2 blank (a uniqueness test), also in the lines labelled level 3. | One clause each. |
| 13 | wording | Sections 4 and 5 | Symbols reused with two meanings: U (digits of higher-level blanks in Lemmas 1 to 3; the bound (n-1)p in (2)), q (a state; the number of sum cells), r (number of blank cells; number of addends in Section 8), h (column index in runs; the count h(x) in Lemma 5). | Rename in Section 5. |
| 14 | wording | Section 7, first bullet; references | "also with several addends ... in O(m log n) time": thesis Theorem 3.9 states O(k^3 m log n) for k addends (checked in the extracted thesis text). Elgot and Trakhtenbrot are named but not in the reference list. | Adjust. |
| 15 | wording | Section 6.1 | Round-1 issue 12(b) (the reading used is the one most favourable to the paper) is not in the text of Section 6.1; only Section 10 mentions "five readings". | One sentence. |
| 16 | wording | Section 10 ("Round 2 (this version). ROUND2") | Placeholder still in the text. | Fill in. |
| 17 | wording | Section 9, row 3 (strength of the exhaustive check for Section 5) | Mutation test: a wrong sign in the break points of `fast.lift` is not detected by `exhaustive_small.py` (99,430 instances, 0 mismatches with the bug present), although the mutated behaviours differ from the true ones for bases 2 and 3 as well; I did not determine why no answer changes there. The bug is detected by `fast_unit.py` in 0.2 s, by `crosscheck.py` in 1.3 s, and by my spot checks B, F and G (base 2 at levels 4 to 6). So the exhaustive run (bases 2 and 3, levels up to 3) is weaker evidence for Section 5 than for Section 4. | Say that Section 5 rests mainly on rows 2, 4, 5, 6; consider adding level 4 or base 4 to the exhaustive run. |

## 1. Evidence

### 1.1 Numbers in the note against the evidence files

Every sum and percentage was recomputed by hand from the files in `evidence/bookworm/`.

| Statement in the note | Evidence | Match |
|---|---|---|
| fast_unit: 148,896 and 21,504 cases, at most 21 pieces | `fast_unit.txt`; also derived from the loops: 188 (lo, hi) pairs x 33 x 6 shapes x 4 bases = 148,896; 64 columns x 3 levels x (19 + 25 + 31 + 37) = 21,504 | yes |
| exhaustive: 99,430 instances | 81 + 256 + 625 + 192 + 500 + 1,080 + 2,187 + 16,384 + 78,125; each family size also derived (for example 4^7 = 16,384) | yes |
| crosscheck: 65,000 (27,719 yes); 44,770 fillings; 31,970 compared | 10,668 + 8,359 + 7,054 + 1,638; 10,668 + 16,718 + 14,108 + 3,276; 14,186 + 14,222 + 3,562 | yes |
| planted: 65,000 (54,710 yes); 89,420 fillings; 32,467 compared | 20,000 + 16,736 + 14,605 + 3,369; 20,000 + 33,472 + 29,210 + 6,738; 14,424 + 14,384 + 3,659 | yes |
| fast_crosscheck: 32,500 and 4,900; 15,007 fillings | 3 x 10,000 + 2,500; 3 x 1,500 + 400; (6,627 + 5,734 + 1,288) + (735 + 518 + 105) = 13,649 + 1,358 | yes |
| huge bases: at most 0.07 s | largest 0.067 s | yes |
| scaling: 0.758 s for 1,600 columns; state set at most 16 | `scaling.txt` | yes |
| Section 6.3: 106 of 8,192; 159 of 14,186; 302 of 14,424; "1.1 to 2.1 percent"; thesis 18 and 795, 46 and 493, 89 and 510 | 1.29 %, 1.12 %, 2.09 %; the three files | yes |
| Section 8: 9; 19,683; 3^19683; R_i at most 19 | 3^9 = 19,683; 19 in `crosscheck_planted.txt` | numbers yes; the sentence about 19 is too broad (issue 2) |
| Section 10: 2,809,618; 139,000; 29,000; 4.36 million; five readings; twelve issues; 21,000; 79 | round-1 report: 100,000 + 24,000 + 12,000 + 3,000; 26,000 + 3,000; 4,362,254 | yes |

The counts of returned fillings show that no witness check was skipped: at levels 2 to 4 the
count is exactly twice the number of yes-answers in all six lines.

### 1.2 Reruns (all with `python3 -B`, logs in `audit_logs/audit_rerun_*.txt`)

| Script | Result |
|---|---|
| `bookworm/tests/smoke.py` | ALL PASS |
| `bookworm/tests/fast_unit.py` | identical to `fast_unit.txt` |
| `bookworm/experiments/exhaustive_small.py` | identical apart from the time (18 s) |
| `crosscheck.py 20000 1` | identical apart from the time (273 s) |
| `crosscheck.py 20000 7 planted` | identical apart from the time (188 s) |
| `fast_crosscheck.py 10000 3` | identical apart from timings (655 s; largest Part 4 time 0.074 s, with other jobs running) |
| `scaling.py` | every field identical except the timings (0.818 s instead of 0.758 s for 1,600 columns) |

### 1.3 Do the descriptions say what the scripts do

Read: all six scripts and `research/candidates/sweep_scripts/levelk_addition_sanity.py`.
I replayed the generators with the evidence seeds, without brute force
(`audit_replay_generators.py`); the replay reproduces every yes-count and every in-model count
of the evidence files, so the tabulations below describe the evidence runs.

* Row 2 (`fast_unit.py`): accurate. All six shapes of blank cells; lo and hi in -8..8 or
  infinite; x in -16..16; column patterns over levels 1 to 3.
* Row 3 (`exhaustive_small.py`): accurate, including the top-cell range.
* Rows 4, 5 (`crosscheck.py`): accurate. Base drawn uniformly from 2..10 before rejection
  (issue 12); 1 to 4 columns; top cell written 0/1 in 46,236 of 65,000 random instances, a
  written digit >= 2 in 7,515, a blank in 11,249; 3,890 instances have no blank at all.
* Row 6 (`fast_crosscheck.py`): bases wrong (issue 3); kind of filling check not stated
  (issue 4). Part 3 uses 1 to 6 columns and all 50 bases 11..60 (each at least 65 times).
* Row 7 (Part 4): accurate; it says itself that this is not an independent verification
  (see issue 12 for the level of the known-answer instances).
* Row 8: wrong script reference (issue 6). Row 1: issue 7. Row 9 (`scaling.py`): accurate.

## 2. Round-1 issues

| Round-1 issue | Dealt with in v0.2 | Is the fix right |
|---|---|---|
| 1 prior work by the authors (major) | Yes: Section 2 "Not new", Section 6.2, Section 6.3, Section 7, references; `10A + 10_ = 2__` added; Theorem B dropped; Lemma 13 paragraph reworded; Section 10 says the authors were not asked | Yes. I read the proof of thesis Theorem 4.2 in the extracted Japanese text: the description in Section 6.2 matches it (labels as in Theorem 3.4 for columns without a level-2 blank; both edges leaving a vertex set to 0 when both are non-zero; labels of 2 or more set to 0; label 1 by Lemma 4.4 otherwise; a path whose labels multiply to 1), and `thesis_level2` implements that description. Theorem numbers 3.4, 3.5, 3.9, 4.2 and Section 5.3 are as cited; see issue 14 for the bound with several addends. "No longer version of the paper was found" is still in Section 6.3; it is now accurate in context |
| 2 title and cost model | Yes: title has "for every fixed k"; Section 1 defines polynomial as polynomial in m and log n; Theorem A | Yes, given Section 5 |
| 3 top cell | Yes: Section 1, Section 6.3, table, script output | Yes |
| 4 denominator | Yes: 159 of 14,186, restricted to top 0/1 in the script | Yes (replay: 14,186 instances with top 0/1) |
| 5 bases | Yes in `crosscheck.py` (`randint(2, 10)`) | Partly: the same mistake is back in the new script and its table row (issue 3) |
| 6 direction of errors | Yes: printed by `exhaustive_small.py`; necessity argument in 6.1 | Yes |
| 7 size of R_i | Yes: recorded by `crosscheck.py`; Section 8 reworded | Partly: the new sentence is again too broad (issue 2) |
| 8 (a) to (e) missing sentences | Yes, all five (Section 1; 4.1; end of 4.2; running time in 4.4; 6.1) | Yes |
| 9 witness for k = 1 | Yes in Section 4.4 | Yes for Section 4; the same gap is new in Section 5 (issue 5) |
| 10 extensions | Yes: boundary columns; cap t + 1 and accept at t; "tested by the referee on 21,000" | Yes |
| 11 subtraction in the theorem | Yes: "as defined in Section 4.5"; row swap cited | Yes |
| 12 (a) Lemma 17 correct, (b) most favourable reading | (a) yes; (b) not in Section 6.1 | (a) yes; (b) open (issue 15) |
| 13 "independently" and top-cell range | Yes: "coded separately ... (same idea as Section 4, different code)"; top-cell range stated | Yes |

## 3. Internal consistency

* Theorem A0 against Section 4: consistent. Theorem A against Section 5: consistent except the
  filling for k = 1 (issue 5) and the reused constant (issue 9).
* "What is new and what is not" against Sections 6 to 8: consistent.
* Title: accurate for what Theorem A states.
* Cross-references after the reorganisation: all section and lemma references checked one by
  one. Wrong: "the first three scripts" (issue 6). Unfilled: "ROUND2" (issue 16). All others
  point to the right place (Sections 4.5, 6, 6.3, 7, 8, 9, 10; Lemmas 1 to 6; facts (i) to (iv);
  formulas (1) and (2)).
* Constants.
  * C_2 = 2 x 9 x 2^2 = 72: correct. C_3 = 3 x 19,683 x 81 = 4,782,969 ("about 4.8 million"): correct.
  * |Q_2| = 3^9 = 19,683: correct.
  * "at most 469 pieces": 7 -> 29 -> 117 -> 469 under M -> 4M + 1, three times because a column
    has three cells: correct, and loose (issue 10).
  * "integers of absolute value at most 4n": correct, and loose (issue 10).
  * "at most 3m + 1 levels are non-empty": correct (3m cells plus the top cell).
* Stronger than proved: issue 5; the two statements about the experiments (issues 1, 2);
  the status line (issue 8).
* Weaker than it could be: issue 10.
* Section 9, "levels above 4 were not run by these scripts (the referee ran levels 5 and 6
  with its own code)": the referee's code is the Section 4 algorithm. Before this audit the
  digit-free algorithm had not been run above level 4 by anyone (now: spot check G below).

## 4. Code hygiene and mutation test

`brute_force` and `brute_exactly_one` evaluate the definition literally: every filling of the
level-k blanks, then for each lower level a count of the fillings for which the next statement
holds (stopping at two is sound), validity by the carry rule over the m columns and the boundary
column with final carry 0. `blanks` includes the top cell. No `try`/`except` anywhere in
`bookworm/`. The memo tables test `is not None` and never store `None`.

Places where a check could be vacuous, and what I found:

* `crosscheck.py`: the witness check is skipped when the filling is `None`. The counts show it
  never was at levels 2 to 4. At level 1 `solve_fast` returns no filling (issue 5).
* `fast_crosscheck.py` Part 4: `ok = (not got) or ...` is true without a check when the answer
  is no; in the evidence all 12 answers are yes, so the check ran.
* `fast_crosscheck.py` Part 3 compares the two algorithms of the note with each other; both
  import `_accepting` and `_initial` from `restoration.py`. A bug there is caught only by the
  parts that use brute force (mutant M1 confirms: caught by Part 1).
* `smoke.py` does not call `solve_fast` or `thesis_level2`.

Mutation test (`audit_mutation_runner.py`; copies in `audit_mutants/`; random runs shortened to
`crosscheck.py 2000` and `fast_crosscheck.py 400`; times are seconds to the first reported
problem, four jobs in parallel; "-" = ran to the end without noticing):

| Mutant | smoke | fast_unit | exhaustive_small | crosscheck 1 | crosscheck 7 planted | fast_crosscheck |
|---|---|---|---|---|---|---|
| M0 no change | - | - | - | - | - | - |
| M1 `_accepting`: cap 2 -> 1 | 0.0 | - | 0.1 | 18.0 | 10.2 | 0.1 (Part 1) |
| M2 `Tower.step` level 1 adds 1 instead of the incoming count | 0.0 | - | 0.0 | 5.8 | 3.5 | 32.8 (Part 3) |
| M3 `lift`: `hi - L` -> `hi + L` (wrong sign) | - | 0.2 | **-** | 1.3 | 3.6 | 13.5 (Part 2) |
| M4 `capped_hits`: `lo < hi` -> `lo <= hi` | - | 0.1 | 0.2 | 5.3 | 3.1 | 0.1 (Part 1) |
| M5 `solve_fast` returns digits outside the chosen piece (answer unchanged, filling wrong) | - | - | - | 4.6 | 2.8 | 12.1 (Part 2) |
| M6 `lift`: cap 2 -> 3 | - | 0.3 | - | - | - | - |
| M7 `base_pieces`: n -> n + 1 | - | 0.2 | 0.1 | 0.1 | 0.1 | 0.0 (Part 1) |

Every real bug (M1 to M5, M7) is detected by at least three experiments within seconds. M6 is
not a bug in the answers: a cap of 3 in one place only splits "2 or more" into two labels, and
all later steps are sums and products capped at 2; it is correctly flagged by `fast_unit.py`
(the stored behaviour differs from the definition) and correctly not flagged by the
end-to-end comparisons. Weak spot: M3 against `exhaustive_small.py` (issue 17).
`smoke.py` detects only the two mutants in `restoration.py`; it cannot see `fast.py`.

## 5. Spot checks of my own against the definition

`audit_spotchecks.py`. The definition is evaluated by a function written for this audit
(validity by integer arithmetic A + B = S, exact counts, no early exit); it shares no code with
`bookworm/` or `ref_impl.py`. Both `solve` and `solve_fast` are compared with it, and every
returned filling is checked with it; a sample is also compared with `ref_impl.py`.

| Family (none is produced by the project's generators) | Instances | Yes | Fillings checked | Disagreements |
|---|---|---|---|---|
| A. sum row and top cell all blank, addends written; every level pattern, every addend digit; bases 2 to 5, up to 3 columns, levels up to 4 | 13,859 | 13,859 | 27,718 | 0 |
| B. every cell blank, every level pattern; base 2 (1, 2 columns), bases 3, 4, 5, 7 (1 column); levels up to 5 | 19,630 | 5,264 | 10,528 | 0 |
| C. exactly one blank, of level 4, among written digits (exhaustive, bases 2, 3, 5, 10; top written 0, 1, 2); plus 4,000 with one further blank of level 1 to 3 | 34,093 | 7,662 | 15,324 | 0 |
| D. base 2 with 8 to 14 columns, at most 13 blanks, levels 1 to 4 | 6,000 | 2,626 | 4,461 | 0 |
| E. bases 11 to 300 against the definition (at most 3 blanks; `solve` only up to base 60) | 5,000 | 3,140 | 3,905 | 0 |
| F. sum row, top cell and one addend row all blank | 5,748 | 3,360 | 6,720 | 0 |
| G. levels 5 and 6 (base 2 one column exhaustively; random, bases 2 to 4) | 12,400 | 6,033 | 12,066 | 0 |
| Total | 96,730 | | 80,722 | 0 |

Family A is all "yes" by construction (the sum is forced at every level); it tests exactly that.
The same checks pointed at mutants M1, M3, M4, M5 report disagreements (`audit_spot_teeth.txt`),
so they are not vacuous.

Worked examples of Section 6 (`audit_spot_examples.txt`), all as the note says:

| Instance | Definition | Paper's algorithm | Thesis algorithm | Solutions |
|---|---|---|---|---|
| base 10, `10_ + 10_ = 2_0` | no | yes (wrong) | no | 10 |
| base 10, `10A + 10_ = 2__` | no | yes (wrong) | yes (wrong) | 10 for each A = 0..9 |
| base 2, `01 + 0_ = __` | no | yes (wrong) | no | 2 |
| base 10, `10_ + 10_ = 200` | yes | yes | no (wrong) | 1 |

## Unresolved

Counted as unresolved because I could not fully verify them myself.

* U1. Section 5 as a proof. I read Lemma 5 (all four facts and the case analysis), Lemma 6 and
  the Corollary and found no error; Lemma 4 I read once. This lens did not do a line-by-line
  check, and I did not derive the constant of Theorem A (issue 9).
* U2. The thesis. I read the proof of Theorem 4.2 from the extracted Japanese text, not from
  page images, and did not check the table behind its Lemma 4.4 or the effect of its
  leading-zero rule beyond the note's remark.
* U3. Bibliographic claims of Section 7 (Droste and Gastin Lemma 6.1, Marx 2008, the fewest
  clues paper): not opened by me.
* U4. Who wrote `levelk_addition_sanity.py` (the "other AI agent").
* U5. Bases above 300 against the definition, bases above 60 with more than 3 blanks, and
  levels above 6: no check exists.
* U6. No human expert has read the note.

## Checks performed

1. Every number of Sections 6.3, 8, 9 and 10 compared with the evidence files and the round-1
   report; all sums, percentages and family sizes recomputed.
2. Seven reruns (smoke, fast_unit, exhaustive_small, crosscheck twice, fast_crosscheck,
   scaling): all reproduce.
3. All six scripts read; generators replayed with the evidence seeds to tabulate bases,
   columns, top cells, pieces and state-set sizes.
4. Piece counts and break points for every column pattern, bases 2 to 10^30, levels up to 4.
5. Round-1 issues 1 to 13 checked one by one against v0.2; thesis proof of Theorem 4.2 read.
6. Whole note read for consistency; every cross-reference and constant checked.
7. `brute_force` read; vacuous-pass analysis; mutation test with seven mutants and a control.
8. 96,730 instances in seven families against my own evaluator of the definition; the four
   examples of Section 6.
9. Edge test of `solve_fast` on bases 10^30 to 10^400.

## Files (all under `research/bookworm/verification/round2/`)

* `audit_report.md` - this report.
* `audit_pieces.py`, `audit_replay_generators.py`, `audit_ri_and_pieces_witness.py`,
  `audit_spotchecks.py`, `audit_mutation_runner.py` - scripts; usage line in each docstring.
* `audit_logs/` - every output quoted above.
* `audit_mutants/` - eight copies of `bookworm/`, seven with one deliberate bug each
  (`audit_README.txt` there lists them). They are deliberately broken; delete after reading.
