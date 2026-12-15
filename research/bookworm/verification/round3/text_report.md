# Round 3 referee report, lens: the corrected text and numbers (note v0.3)

Status of this report: FINAL (written 24-25 November 2026, second attempt; all five checks
done, verdict and issue list at the end). Reviewer: AI referee (Claude), adversarial brief.
Not a human expert.

Nothing outside `research/bookworm/verification/round3/text_*` is written by this review.
The first attempt at this lens was cut off before writing any finding; its scripts and raw
outputs (`text_examples*`, `text_pieces*`, `text_counts_6_3*`, `text_mutation*`,
`text_rerun_*`, `text_code_fixes_output.txt`) are reused here after reading each script.

## Plan

1. Round-2 issues: every issue of `round2/section5_report.md`, `priorwork_report.md`,
   `audit_report.md` against note v0.3 and the code. Table.
2. New or rewritten statements: (a) Section 2 bullets; (b) Section 5.4 pieces sentence, the
   new paragraph "Size of the numbers", Section 5.5; (c) Section 6; (d) Section 7; (e) the
   reference list against `novelty_check.md`.
3. Numbers of Sections 5.4, 6.3, 8, 9, 10 against `evidence/bookworm/` and the reports;
   the Section 9 table against the scripts; the planted-error row.
4. Whole-note read-through.
5. README.md section and the last AI_USE_LOG.md entry.

Results are appended below after each check.

## Check 1. The round-2 issues, one by one

Method: each issue of the three round-2 reports compared with the text of note v0.3 and,
where it concerned code or a script, with `bookworm/fast.py`, `bookworm/restoration.py`,
`bookworm/tests/`, `bookworm/experiments/` as they are now. Code defects re-tested with
`text_code_fixes.py` (output `text_code_fixes_output2.txt`).

"Done" = dealt with and the fix is right. "Partly" = something of the issue is left.

### 1a. `round2/section5_report.md`

| Issue | v0.3 | Fix right? |
|---|---|---|
| 5.4 "no column needed more than 21 pieces" (false) | Done. New sentence: 9, 13, 17, 21, 25, 27 for bases 2 to 7, 29 from base 8 on | Yes; numbers reproduced from the definition for bases 2 to 12 (`text_pieces_output.txt`) and equal to `fast_unit.txt`. See check 2(b) for the clause "reached by a column with blanks of three different levels" |
| code: crash for bases >= 2^1024 (float infinity) | Done: `None` as infinity, integers only | Yes: both crash instances (2^1024+1 and 10^309) now answer "no" |
| code: no filling at level 1 | Done in code (`solve_fast`, branch `k == 1`) and in Section 5.5 ("For k = 1 remember one predecessor per carry ...") | Yes: 3,000 erased additions (bases 2 to 2^1100+7) all get a valid filling; 3,000 random level-1 instances, bases 2 to 5, agree with brute force, 0 wrong fillings. The sentence of 5.5 is correct (beta_1(x_i)((c,c')) > 0 iff some filling has x_i + d(w) = n c' - c) |
| code: time quadratic in the number of columns | Done: back-pointers in `solve_fast` and (change (1)) in `restoration.solve` | Yes: `solve_fast`, base 10^18, level 3: 45, 50, 54, 75 microseconds per column for 8,000 to 64,000 columns (mild growth, not a doubling); `restoration.solve`, level 1, base 2, all cells blank: 21.3, 20.3, 21.8, 21.9 microseconds per column for 10,000 to 80,000 columns (was 193 to 2,908 in `code_logs/code_perf2.log`) |
| Lemma 6: equality tests of behaviours not counted | Done (statement of Lemma 6 and Running time of 5.5) | Yes |
| 5.2: the domain of beta_j depends on the column | Done (parenthesis at the end of the definition) | Yes |
| 5.1: boundary column not mentioned | Done | Yes (e = -t, only pairs (0,0) and (1,0)) |
| 5.5: filling for k = 1 needs a sentence | Done | Yes |
| same letter C_k in Theorems A0 and A | Done: D_k | Yes; but D_k is nowhere given explicitly (see check 4) |
| code merges pieces, text did not say so | Done ("Size of the numbers": "the program does this") | Yes |
| Section 8: "never more than 19 elements" | Done: 35, and 36 / 153 / 79 on Part 5 | Yes, equal to the evidence files (check 3) |
| Section 9: Part 2 "bases 2 to 10" but the script used 2, 2, 3, 3, 4, 5, 10 | Done in the script (`list(range(2, 11))`) | Yes |
| Part 4 meets only columns with at most 7 pieces | Done: Part 5 (dense, huge bases, against the referee's own implementation); the Part 4 row now says "A timing and consistency check only" | Yes |

### 1b. `round2/priorwork_report.md`

| # | Issue | v0.3 | Fix right? |
|---|---|---|---|
| 1 (major) | classical theorem also covers a base in the input | Done: Section 2 fourth bullet, Section 7 second bullet, "Still open" in Section 10 | Mostly; three wording points in check 2(d) |
| 2 (major) | `10_ + 10_ = 200` not robust | Done: `1A_ + 10_ = 250` is the example, the simpler one is marked "under the literal reading" | Yes (hand check in check 2(c)) |
| 3 | thesis counts are outside the thesis's model | Done: second paragraph of 6.3 | Yes; all three lines of numbers reproduced (check 2(c)) |
| 4 | "O(nm) in the paper" for level 2; "the claim is true" | Done: Section 1 last paragraph, Section 2 third bullet ("I believe") | Yes: the paper states O(nm) only for the level-1 algorithm (end of its Section 6.1) and O(n) in Lemma 17 |
| 5 | attributions to report and thesis | **Partly.** Section 2 and Section 7 are now right. Left: (i) Section 1, "earlier texts by some of its authors (Section 7) state O(m log n)": only the thesis does; the report says "線形時間" (linear time) with O(1) column tests and Θ(m). (ii) Section 6.3, "The counting argument that is needed is in the earlier report and thesis": the report (its Section 2.1.4) contains no counting argument, only Corollary 2.5 as a statement; the recurrence is in the thesis, Section 3.1.4 | see issues T1, T2 |
| 6 | exact count has about 2m log n bits | Done (parenthesis in the second bullet of Section 2) | Yes; see check 2(a) |
| 7 | Marx second-hand; 3-CNF versus arbitrary formulae | **Partly.** Second-hand attribution is now stated. But the text says the case k = 2 of the paper's theorem "is" the completeness of EXISTS EXISTS! 3SAT; the paper's Theorem 11 is for arbitrary formulae, the compendium entry L21 for 3-CNF | see issue T3 |
| 8 | references | Done: Elgot and Trakhtenbrot added, the report moved to "Read for this note", preprint caveat for Lemma 6.1, FUN 2016 caveat, the sentence about "marked read" replaced. Not taken up: the preprint credits the lemma to earlier work ("[6, 7]"); Elgot's page range 21-51 or 21-52 | wording only |
| 9 | Lemma 13 quotation | Done: "admits a unique solution" | Yes, exact (paper: "... with addition and subtraction admits a unique solution is in P") |
| 10 | "the authors'" | Done in the note. Left in code only: comment in `restoration.py` line 360, "the level-2 algorithm of the earlier version" | Yes |
| 11 | O(m log n) "as the thesis states" needs the thesis's model | Done in 6.3 ("in the paper's model"). But the opening of Section 6 still says without restriction "The results they are meant to prove are true (Section 6.3)" | see issue T4 |
| 12 | `smoke.py` had one of the examples | Done: `smoke.py` now has all examples and calls `thesis_level2` and `solve_fast` | Yes; the row says "six examples of Section 6", the text of Section 6 has five (issue T5) |
| 13 | statement of Lemma 4.4, not its tables | Done (third remark of 6.2) | Yes |
| 14 | "valid path" is a reading; thesis argues one direction only | Done (6.1 and first bullet of 6.2) | Yes; both checked against the paper and the thesis text |
| 15 | informal description of the thesis | Done (second remark of 6.2) | Yes (thesis 4.1: "1重の虫食い(白い空欄)，一桁の数字のいずれか"; Definition 4.1 digits only) |
| 16 | example with leading zeros | Done: `11 + 1_ = 1__` | Yes |
| 17 | "printed so far are not correct" too broad | Done (first bullet of Section 2) | Yes |

### 1c. `round2/audit_report.md`

| # | Issue | v0.3 | Fix right? |
|---|---|---|---|
| 1 | 21 pieces (5.4 and Section 9 row 2) | Done; `fast_unit.py` now runs bases 2 to 9 and `crosscheck.py`, `fast_crosscheck.py` record the number | Yes |
| 2 | R_i "never more than 19" | Done; recorded in every part | Yes |
| 3 | Part 2 bases | Done | Yes |
| 4 | which check applies to which fillings | Done (row 6) | Yes |
| 5 | filling for k = 1 | Done (text and code) | Yes |
| 6 | "the first three scripts" | Done | Yes |
| 7 | examples in `smoke.py` | Done | Yes (count: issue T5) |
| 8 | Status: "found no error" | Done: "found no error in the proofs" | Yes |
| 9 | C_k used twice | Done: D_k | Yes |
| 10 | optional: observed values | Done (5.4) | Yes |
| 11 | float infinity | Done | Yes |
| 12 | rejection step; known-answer instances are uniqueness tests | Done (rows 4 and 8) | Yes |
| 13 | symbols with two meanings (U, q, r, h) | **Partly.** L, U, p, q, h of Section 5 are gone (dmin, dmax, A, S, hits). New clashes: b is the second addend digit in 5.1 and a value of beta_{j-1} from 5.2 on; t is the top cell (Section 1, 5.1: "e = -t"), an integer variable in Lemma 5 ("f(t)") and the count in "exactly t" (Section 8); A and S in (2) are numbers of cells while A is also Theorem A and the level-2 blank of Section 6, and S_j(U) is the statement of Section 4.3; "a addends" in Section 8 next to the digit a | wording, issue T6 |
| 14 | k^3 for several addends; Elgot, Trakhtenbrot | Done | Yes (thesis Theorem 3.9: O(k^3 m log n)) |
| 15 | most favourable reading | Done (6.1) | Yes: of the five readings of the round-1 report the one used has the fewest errors (106 of 8,192; the others 870 to 1,438) |
| 16 | placeholder ROUND2 | Done. (The "Round 3" paragraph is the new placeholder; ignored as instructed) | Yes |
| 17 | exhaustive run weak for Section 5 | Done: bases 4, 5, 8 and level 4 added; sentence "rests mainly on rows 2 and 4 to 7" | Yes for the text: the sentence is right and still needed. With the new families the wrong-sign mutant that the audit's run missed is caught (84 mismatch lines, `text_mutation_output.txt`), but three other single-line faults in `lift` still pass all 110,032 instances (check 3d, issue N4) |

### Not dealt with, or only partly (all minor or wording)

* T1 (wording, Section 1 last paragraph): "earlier texts by some of its authors (Section 7) state
  O(m log n)". Only the thesis states O(m log n); the 2024 report states linear time.
* T2 (minor, Section 6.3): "The counting argument that is needed is in the earlier report and
  thesis". The report has the statement (Corollary 2.5) without an argument; its Section 2.1.4
  labels edges 0/1 and proves decision and construction only. The argument is in the thesis.
* T3 (wording, Section 7 third bullet): "is the completeness of EXISTS EXISTS! 3SAT" should be
  "follows from" (3-CNF is a special case of the paper's arbitrary formulae).
* T4 (minor, Section 6, first paragraph): "The results they are meant to prove are true". For the
  thesis's Theorem 4.2 (O(m log n) with the leading-zero rule) this is not shown anywhere in
  the note: Section 5 is proved without restricted cells and Section 8 lists the extension as
  open. Section 6.3 itself is careful ("in the paper's model"); the opening sentence is not.
* T5 (wording, Section 9 row 1): "the six examples of Section 6". Section 6 of v0.3 contains five
  examples; the sixth one in `smoke.py` (`01 + 0_ = __`) is the round-1 referee's, which the
  text only mentions.
* T6 (wording): symbol clashes listed under audit issue 13.

## Check 2. New or rewritten statements

### 2(a) Section 2, "What is new and what is not"

| Bullet | Checked against | Result |
|---|---|---|
| 1 "New ... two algorithms with proofs and bounds ... the two level-2 algorithms found in print ..., read literally, give wrong answers on explicit small instances" | Sections 4 to 6; examples recomputed (2(c)) | Correct and limited to what was checked |
| 2 "Not new: level 1 ... in time linear in m is in a 2024 technical report by three of the paper's authors and, with the bound O(m log n) and the counting recurrence written out, in Irino's 2025 thesis" | report Theorem 2.4 and Corollary 2.5 ("線形時間"); thesis Theorems 3.4, 3.5 and Section 3.1.4 (recurrence dp[i+1][j] = ...) | Correct |
| 2, parenthesis: "An exact count can have about 2m log n bits, so 'O(m log n)' for counting is meant with unit-cost arithmetic; the uniqueness test only needs counts capped at 2" | own reasoning; thesis 3.1.4 | Correct. With every cell blank the two addends are free and the sum is determined: n^(2m) solutions, i.e. 2m log2(n) bits. The thesis itself says the dynamic programme takes "O(m) 時間", so it counts one operation per step; "is meant with unit-cost arithmetic" is a fair description of the thesis, not only an interpretation |
| 3 "Level 2 ... claimed in the thesis (as O(m log n)) and in the paper (as polynomial time). I believe the claim is true ..." | thesis Theorem 4.2; paper Theorem 2 | Correct |
| 4 "In hindsight ... follows from a classical theorem on finite automata: directly when the base is fixed, and also when the base is part of the input, by writing the columns bit by bit ... What this note adds is explicit algorithms with explicit and small bounds, programs, and tests" | Section 7; round-2 report | First sentence correct (details in 2(d)). Last sentence: **issue T7** |

* **T7 (minor, Section 2 fourth bullet; same point in Section 7, end of the second bullet).**
  "explicit algorithms with explicit and small bounds". (i) The bound of Theorem A is not
  explicit: D_k is described ("D_k collects these costs") and never written down; only C_k
  of Theorem A0 is. (ii) "small" contradicts the next paragraph of the same section ("C_k and
  D_k grow extremely fast with k") and Section 8 ("useless as numbers from k = 4 on";
  |Q_3| = 3^19683). What is small is the bound for k = 2 and 3 (72 and about 4.8 million),
  the 469 pieces, and the sets seen in the experiments. In Section 7, "what the classical
  theorem does not give is ... its small number of states and pieces, or any usable bound"
  has the same problem: the number of states of the note is itself a tower in k, and an
  automaton built from the classical theorem also comes with a (tower) bound. Suggested:
  "explicit algorithms, an explicit bound for the algorithm of Section 4 (72 n^3 m for
  k = 2), a treatment of large bases with at most 469 pieces per column, programs, and tests".

### 2(b) Section 5.4 and 5.5

**The sentence on the number of pieces** ("9, 13, 17, 21, 25, 27 for bases 2 to 7 and 29 for
every base from 8 on that was tried (up to 10^30 by a reviewer); it is reached by a column
with blanks of three different levels").

* Numbers: reproduced from the definition of beta_j by enumeration of digits, bases 2 to 12,
  all 125 patterns of cells with levels 0 to 4 (`text_pieces_output.txt`, script read: it
  tabulates beta_j on [-5n-8, 5n+8] and counts changes of value; independent of `bookworm/`).
  Same numbers from my own implementation of the construction and from `bookworm.fast.lift`
  for 52 bases up to 10^400 and levels up to 6 (`text_size_of_numbers_output.txt`:
  "most pieces merged"). Both round-2 reports did go up to 10^30. Correct.
* "it is reached by a column with blanks of three different levels": true for every base
  (`text_pieces_threelevels_output.txt`). For bases 2 to 6 other columns reach the maximum
  too (for base 2 and 3 already three level-1 blanks at level 1; for bases 4 to 6 a column
  with two blanks of one level and one of another); from base 7 on only the three-level
  columns do. The sentence does not say "only", so it is not wrong. Wording at most.

**The new paragraph "Size of the numbers".** Proof read step by step:

1. "The signed sum of all blanks of a column lies between -(n-1) and 2(n-1)": yes (at most two
   addend cells, one sum cell).
2. "for x <= -2n every filling of the blanks of levels up to j gives e <= -2, for x >= 2n every
   one gives e >= n+1": yes (-2n + 2(n-1) = -2; 2n - (n-1) = n+1).
3. "no filling reaches one of the four numbers ... Every beta_j is constant on x <= -2n and on
   x >= 2n": true, but the step from "no filling reaches" to "constant" is not spelled out.
   It needs: if no filling of the blanks of levels <= j started from y reaches the four numbers,
   then beta_j(y) is one fixed object Z_j (Z_1 = the zero function, Z_j = "cap(n^(r_j)) on
   Z_{j-1}", r_j the number of level-j blanks), by induction on j. One cannot simply apply
   "beta_{j-1} is constant on x <= -2n" to x + d(w), because x + d(w) can be larger than -2n.
   One sentence more would do. **Issue T8 (wording).**
4. "if neighbouring pieces with equal values are merged ..., all end points of pieces lie
   between -2n and 2n": follows from 3 (the first piece ends at -2n or later, the last starts
   at 2n or earlier).
5. "the numbers lo_p - dmax, ..., hi_p - dmin + 1 ... lie between -4n and 4n": follows from 4
   with 0 <= dmax <= 2(n-1), -(n-1) <= dmin <= 0: lo_p lies in [-2n+1, 2n] and hi_p in
   [-2n, 2n-1], so all four numbers lie in [-4n+3, 3n-1]. Correct, and loose (measured: 2n+1).

By program (`text_size_of_numbers.py`, output `text_size_of_numbers_output.txt`; and
`text_size_of_numbers_variant.py`):

* Part A, from the definition by enumeration, bases 2 to 8, all 216 patterns with levels 0 to
  5, j = 0 to 5 (1,296 cases per base): beta_j is constant on x <= -2n and on x >= 2n in every
  case; 0 violations. The claim is sharp: for every base some column changes value between
  -2n and -2n+1, and some between 2n-1 and 2n.
* Part B, my own implementation of Lemma 5 and of the construction of Lemma 6, written from
  the text, 52 bases (2 to 40, 61, 100, 257, 1000, 10^6, 10^9+7, 10^18, 2^64+13, 10^30,
  2^521-1, 2^1024+1, 2^1100+1, 10^400), all 343 patterns with levels 0 to 6, j = 1 to 6:
  with merging the largest |end point| is exactly 2n and the largest |number formed| exactly
  2n+1, for every base. Its pieces are identical to those of `bookworm.fast.lift` in all
  52 x 2,058 cases and equal to the definition in all 7 x 1,080 cases where both exist.
  So levels above 3 and huge bases add nothing new (a column has three cells).
* The condition "if ... merged" matters only in one corner. Following the proof of Lemma 6
  literally (no merging; a level without blanks keeps the pieces) the numbers formed stay
  within 2n in absolute value. Without merging AND with the construction also run at levels
  that have no blank, the end points creep by one per level and reach 2n+5 at level 6, which
  for base 2 is 9 > 4n = 8. Step 1 of Section 5.5 should therefore say "merged pieces" (or
  "skip levels without blanks"), since the Running-time paragraph relies on the remark.
  Theorem A does not depend on this (the numbers are O(n) in every variant). **Issue T9
  (wording).**

Verdict on the paragraph: correct as stated.

**Section 5.5, "Returning a filling".** k >= 2: correct. By fact (i) every number of
[x_i + dmin, x_i + dmax] is x_i + d(w) for some local filling w at level k, so a number in
the piece and in that interval gives digits whose behaviour is the value of the piece; the
back-pointers give one piece per column. k = 1: correct (see check 1). Code: `_digits_for`
read; 6,000 level-1 instances in `text_code_fixes.py`, and the fillings of the evidence runs
(check 3).

**Section 5.5, "Running time".** Consistent with Lemma 6 and with the remark. "at most k
applications of Lemma 6 per column" is right (k-1 for k >= 2, one for k = 1). "integers of
absolute value at most 4n": see T9. The other integers the algorithm touches (x_i, x_i + dmin,
x_i + dmax, n c' - c - x_i, the digits) are below 4n in absolute value as well.

### 2(c) Section 6

Sources: the paper's text (Section 6.1, 6.2, 7 read in full), the thesis text (Sections 3.1.4,
4.1, 4.2, 5.3). Examples: by hand (below) and by program (`text_examples.py`, read: own
parser, own counting by A + B = S, own transcriptions of both printed algorithms with edge
labels; it agrees with `bookworm.restoration` on all six instances).

**Quotations.** The three quotations of 6.1, the quotation of Open Question 3 and the words
"admits a unique solution" of Lemma 13 are exact substrings of the paper (one initial capital
lowered). The paper's Lemma 13 reads "Determining whether a given arithmetical restoration
puzzle with addition and subtraction admits a unique solution is in P", and its printed proof
ends with "a reachability test from v0,0 and v0,1 to vm+1,0 or vm+1,1 ... proving Lemma 13".
So the sentence of Section 6.3 on Lemma 13 is accurate and the quotation is exact.

**"Valid path" (6.1).** The paper never defines the term; the note says so and says which
reading it uses. "the reading most favourable to the paper among those tried" is supported by
the round-1 report: on the 8,192 base-2 instances the reading used errs on 106, the other four
on 870 to 1,438.

**Examples, by hand.**

| Example | Hand check | Note's claim |
|---|---|---|
| base 10, `10_ + 10_ = 2_0` | units x + y = 0 (1 way, carry 0, tens digit 0) or 10 (9 ways, carry 1, tens digit 1): 10 solutions, answer no. Printed algorithm: edge (0,0) in the units column (0 + 0 only), (0,0) in the others: yes. Thesis: units labels 1 and 9 from carry 0, both removed: no | correct |
| base 10, `10A + 10_ = 2__` | for each A the level-1 addend digit y is free and the two sum digits follow: 10 solutions for every A, answer no. Printed: A = 9, carries 0: 9 + y = s without carry forces y = 0, s = 9; tens 0 + 0 = 0; path: yes. Thesis: black units column, all four labels 1, kept: yes | correct |
| base 2, `11 + 1_ = 1__` | y = 0: 11 + 10 = 101 (carries 0, 1); y = 1: 11 + 11 = 110 (carries 1, 1). Units edges (0,0) and (0,1) each unique, tens edges (0,1) and (1,1) each unique, top (1,0): two all-unique paths | correct |
| base 10, `1A_ + 10_ = 250` | units: x + y = 0 (carry 0, 1 way) or 10 (carry 1, 9 ways). Tens: A + 0 + c = 5 with no carry out (hundreds 1 + 1 = 2). So A = 5 needs c = 0: exactly one solution, 150 + 100 = 250; A = 4 needs c = 1: 9 solutions; every other A: none. Answer yes, only through A = 5. Thesis: units column white, labels 1 (to carry 0) and 9 (to carry 1) from carry 0: both non-zero, both set to 0 (and the 9 also by the second rule); tens column black, label 1 for carry-in 0 (A = 5) and carry-in 1 (A = 4); no path with product 1: no | correct, including "both edges that leave the start of the units column lead on" |
| base 10, `10_ + 10_ = 200` | tens 0 + 0 + c = 0 forces c = 0, so x = y = 0: one solution, answer yes. Thesis (literal): units labels 1 and 9, both removed: no | correct, and correctly marked "under the literal reading" |

**The three remarks on the comparison (6.2).** (1) Leading zeros: the thesis forbids them
("最上位桁の2重虫食いに0を割り当てることは禁止", "リーディングゼロが禁止"); the leading digits of the
examples are written 1, 1, 2. Correct. (2) Informal description versus Definition 4.1: as the
note says; the argument that it changes no answer is right. (3) Statement of Lemma 4.4, not
its tables: `thesis_level2` labels black columns by enumeration of the statement. Correct.
The description of the algorithm itself matches the Japanese text of the proof of Theorem 4.2
(labels as in Theorem 3.4 for white columns; "vi,j から出る2本の辺のラベルが0でないとき" both set
to 0; "ラベルが2以上" set to 0; black columns label 1 by Lemma 4.4; a path from v_{0,0} to
v_{m+2,0} with product 1; only the direction "path implies unique solution" is argued).
My reading of the Japanese is an AI reading of extracted text.

**Section 6.3, numbers.**

| Statement | Source | Result |
|---|---|---|
| 106 of 8,192; 159 of 14,186; 302 of 14,424; "1.1 to 2.1 percent"; never a wrong "no" | `exhaustive_small.txt`, `crosscheck.txt`, `crosscheck_planted.txt`; 1.29 %, 1.12 %, 2.09 % | equal |
| thesis, paper's model: 18 and 795; 46 and 493; 89 and 510 | same three files | equal |
| 106 / 0 and 18 / 795 on base 2, two columns | recomputed without `bookworm/` (`text_counts_6_3_output.txt`) | equal |
| thesis's own model: 27 and 99 of 4,032; 39 and 516 of 18,000 | `round2/priorwork_report.md`; recomputed (`text_counts_6_3_output.txt`) | equal |
| thesis's own model: 2,484 and 12,393 of 258,048 (base 2, three columns) | `round2/priorwork_report.md`; recomputed in this attempt (`text_counts_6_3_three_columns.py`, 40 s) | equal. The same run gives 14,692 wrong "yes" and 0 wrong "no" of 524,288 for the paper's algorithm, the round-1 figure |

The script `text_counts_6_3.py` models the thesis's rules as: in the leading column no addend
cell is 0 (written or filled) and the sum cell is not 0 when the sum has m digits. That is
the first attempt's reading of the round-2 description; it reproduces the round-2 counts
exactly, so two separately written programs agree.

Issues in Section 6: T2 and T4 (check 1). Nothing else found.

### 2(d) Section 7

**First bullet (earlier work on level 1).** Checked in the Japanese texts (.txt extractions):

| Attribution | Text | Result |
|---|---|---|
| report, Theorem 2.4 and Corollary 2.5: decision, construction, counting "in time linear in m" | 定理2.4 "線形時間アルゴリズムが存在する．また，解の構成も線形時間"; 系2.5 "解の個数を線形時間で数え上げることができる"; "Θ(m)" at the end of 2.1.4 | correct |
| thesis, Theorems 3.4 and 3.5: "the same in O(m log n) for addition and subtraction" | 定理3.4 (加算), 定理3.5 (減算), both "O(m log n) 時間で判定 ... 解の構成および解の個数の数え上げも O(m log n)" | correct |
| "with the counting recurrence written out (its Section 3.1.4)" | 3.1.4: dp[i+1][j] = l(0,0) dp[i][0] + l(0,1) dp[i][1] ... | correct |
| Theorem 3.9: O(k^3 m log n) for k addends | 定理3.9 "O(k3m log n)" | correct |
| thesis Section 5.3 asks about "triple, quadruple, ..." | "さらに3重，4重と拡張していったときに ... 階層構造をもつのかどうか" | correct |
| thesis Theorem 4.2 as O(m log n) (Section 2) | 定理4.2 "2重虫食い算には O(m log n) アルゴリズムが存在する" | correct |

One addition that would be fair to the thesis: its Section 5.3 itself says the double
restoration "can perhaps be treated as the FCP version" of the puzzle, so the link to the
fewest clues problem in the third bullet is already in the thesis.

**Second bullet (regular languages).**

* Fixed base: the argument is stated correctly (validity by a two-state carry automaton; a
  filling is a tuple of sets of positions; EXISTS! is definable; Büchi, Elgot, Trakhtenbrot).
* Base in the input, bit by bit: the argument is right. I re-derived it: with the bits of n
  available in every column, "digit < n" is a comparison with two states per cell, and
  a + b + c = s + n c' is checked low bit first with a bit-level carry in {-2, ..., 2}
  that must be 0 at the end of the column. Three caveats are missing from the sentence:
  1. The automaton must see where a column ends; the number of bits per column is not
     bounded, so the encoding needs a mark on the last (or first) bit of every column. The
     reviewer's program has both marks; the note's sentence has "the bits of n repeated in
     every column" only.
  2. What the theorem gives is a regular language that agrees with the problem on
     well-formed encodings. The set of well-formed encodings itself (the same bits of n in
     every column) is not regular. The note's wording ("gives a linear-time algorithm in
     m log n") is compatible with this; it should not be sharpened to "the yes-instances form
     a regular language".
  3. "(12,800 instances, bases 2 to 40, levels 1 to 3, no mismatch)": the sum is right
     (4,500 + 3,000 + 300 + 5,000). But level 3 was run for bases 2 to 12 only (300 of them
     for bases 6 to 12), only 9,500 are against the definition (bases 2 to 9) and 3,300
     against the project's own Section 4 program. **Issue T10 (wording).**
* "counting runs in a finite semiring keeps a language regular (Droste and Gastin 2007,
  Lemma 6.1 in the authors' preprint)": a fair paraphrase of the lemma as quoted in
  `novelty_check.md` ("Let K be a locally finite semiring. Then any recognizable series ... is
  a recognizable step function").
* "what the classical theorem does not give is the algorithm itself, its small number of
  states and pieces, or any usable bound": see T7. The theorem is effective and its proof
  does give an algorithm and a bound; what it does not give without more work is the
  concrete machines of Section 4, the bound for k = 2 and 3, and the digit-free treatment.
  "Fair" needs that one qualification.

**Third bullet.** The attribution is now second-hand and says so. Entry L21 as quoted in
`novelty_check.md`: "∃∃!-3SAT. Given: 3-CNF formula ... Reference: Marx [52]. Comments:
Σp2-complete." The paper has nine references, none to Marx or to the compendium, so "the
paper proves it without this reference" is right. Left: T3 ("is" should be "follows from";
the paper's Theorem 11 is about arbitrary formulae). I did not open the compendium or Marx's
paper myself (unresolved).

### 2(e) The reference list against `novelty_check.md`

All ten entries compared field by field with the records in `novelty_check.md` (and, for the
first three, with the local copies): authors, titles, venue, volume, issue, pages, year, DOI,
URL agree in every entry (paper: LIPIcs 366, 12:1-12:15; thesis: handle 10119/19825; report:
2024-AL-199 no. 6, pp. 1-8, record 238533; Droste-Gastin 380(1-2):69-86; Büchi 6(1-6):66-92;
Elgot 98(1):21-51; Trakhtenbrot pp. 23-55, 1966; compendium version of 5 October 2008; Marx
401(1-3):62-76; Demaine et al. 748:28-39). The caveats of the round-2 report are in the list
(preprint for Lemma 6.1, Marx not opened, compendium journal record not verified, FUN 2016
abstract). Not resolved by anyone: Elgot's last page (21-51 in the record, 21-52 in Droste
and Gastin's own list) and the volume of the Trakhtenbrot translation. The heading "Verify
before external use" covers this.

## Check 3. Numbers

### 3a. Evidence files: are they what the scripts produce?

* `text_rerun_*.txt` (first attempt, before change (1)) against `evidence/bookworm/` (after):
  `diff` shows differences only in timing fields: the last line of `exhaustive_small`,
  `crosscheck`, `crosscheck_planted`; the "time" lines and the Part 4 seconds of
  `fast_crosscheck`; the seconds column of `scaling`. `smoke` and `fast_unit` are identical.
  The author's claim holds.
* `fast_crosscheck.txt` was replaced at 23:50 while I worked. Compared with the earlier file
  (which I had printed in full before the replacement) and with `text_rerun_fast_crosscheck.txt`:
  every count is unchanged (Part 2 yes 7,544 / 6,406 / 5,439 / 1,221; Part 3 yes 1,100 / 714 /
  533 / 114; Part 5 yes 1,413 / 666 / 410 / 313 / 64; state sets 1, 6, 16, 19 / 1, 6, 35, 19 /
  1, 6, 36, 153, 79; pieces 13, 13, 25, 29 everywhere, plus 29 at level 5). Only timing lines
  changed. One changed timing mattered for the text, see N1 (closed).

### 3b. Every number of Sections 5.4, 6.3, 8, 9, 10

| Statement | Source | Result |
|---|---|---|
| 5.4: 9, 13, 17, 21, 25, 27; 29 from base 8; up to 10^30 | `fast_unit.txt`; round-2 reports; own runs | equal |
| 5.4: 469 = 4(4(4 x 7 + 1) + 1) + 1; 7 pieces of chi | 29, 117, 469 | equal |
| 6.3: all numbers | see check 2(c) | equal |
| 8: 9; 19,683; 3^19683; C_2 = 72; C_3 = 3 x 19,683 x 81 "about 4.8 million" (Section 4.4) | 4,782,969 | equal |
| 8: "the sets R_i had at most 35 elements, except ... Part 5 ..., 36 at level 3, 153 at level 4 and 79 at level 5" | `crosscheck.txt` 16, `crosscheck_planted.txt` 19, `fast_crosscheck.txt` Part 2: 19, Part 3: 35, Part 5: 36 / 153 / 79, `scaling.txt` 16. `exhaustive_small.py` does not record it: replayed (`text_widest_exhaustive_output.txt`), largest 5. Part 4 and `smoke.py` do not record it (few blanks) | equal |
| 8: extensions tested by the referee on 21,000 instances | round-1 report | equal |
| 9 row 2: 208,680 and 160,000; 9, 13, 17, 21, 25, 27, 29, 29 | `fast_unit.txt`; also from the loops: 188 (lo, hi) pairs x 37 values of x x 6 shapes x 5 bases; 125 columns x 4 levels x (6n + 7 summed over n = 2..9 = 320) | equal |
| 9 row 3: 110,032 | sum of the 19 family sizes in `exhaustive_small.txt` | equal |
| 9 row 4: 65,000 (27,719 yes); 55,438 fillings; 31,970 compared | 10,668 + 8,359 + 7,054 + 1,638; 21,336 + 16,718 + 14,108 + 3,276 (= 2 x 27,719); 14,186 + 14,222 + 3,562 | equal |
| 9 row 5: 65,000 (54,710 yes); 109,420; 32,467 | 20,000 + 16,736 + 14,605 + 3,369; 40,000 + 33,472 + 29,210 + 6,738; 14,424 + 14,384 + 3,659 | equal |
| 9 row 6: Part 2: 32,500, 20,610 fillings; Part 3: 4,900, 2,461 | 7,544 + 6,406 + 5,439 + 1,221; 1,100 + 714 + 533 + 114 | equal |
| 9 row 7: 8,500 instances, 0 disagreements, no filling rejected | 4 x 2,000 + 500 | equal |
| 9 row 8: "at most 0.07 s per instance" (text as read at 23:41) | replaced `fast_crosscheck.txt`: 0.082 s (10^30, level 3, 2,000 columns) and 0.083 s (2^1100+1, level 3, 2,000 columns) | differed; **corrected by the author at 23:50 to "under 0.1 s per instance", which is equal: N1 closed** |
| 9 row 10: "about 0.9 s for 1,600 columns at level 2"; "never exceeded 16" | `scaling.txt`: 0.914 s; 16 | equal. Seconds per column 0.54, 0.50, 0.51, 0.55, 0.51, 0.57 ms: "proportional" is fair |
| 10 round 1: 2,809,618; 139,000; levels up to 6; 29,000; 4.36 million; five readings; one major and twelve minor | round-1 report (100,000 + 24,000 + 12,000 + 3,000; 26,000 + 3,000; 4,362,254) | equal |
| 10 round 2, Section 5 referee: 1.17 million; 2.56 million; 367,500; 180,526 and 72,000; 146,490 fillings; 7,253; 66,000 | 1,171,314; 2,564,223; 101,762 + 44,728; 6,000 + 1,253; the report's own "66,000" | equal. "on huge bases (66,000)": 30,000 of them are test (e), which also draws bases 2 to 200 (wording) |
| 10 round 2, earlier-work referee: "Correct with minor fixes."; 564,108; two major corrections | the report's verdict line is "**Correct with fixes.**" | **quotation differs: N2** |
| 10 round 2, audit: 96,730; seven families; bases up to 300; levels up to 6; "Six planted errors all caught" | audit report: seven mutants, six of them real bugs (M1 to M5, M7), all caught; M6 (cap 3) not a bug | equal in substance |
| 7: 12,800 instances, bases 2 to 40, levels 1 to 3 | see T10 | sum equal |

* **N1 (closed; Section 9, row "Huge bases ... Part 4").** The text I read at 23:41 said "at most
  0.07 s per instance"; the evidence file regenerated at 23:50 has 0.082 s and 0.083 s (the
  earlier file 0.067 s, the first attempt's rerun 0.066 s; the value depends on the load of
  the machine). The note was edited at 23:50, while this review ran, and now says "under 0.1 s
  per instance", which agrees with the file. Nothing left to do. Apart from this cell and the
  paragraph "Round 3" I found no other change: every sentence quoted in this report was
  searched again in the 23:50 text and is still there.
* **N2 (wording, Section 10, round-2 table, second row).** The outcome is given in quotation
  marks as "Correct with minor fixes." The report says "Correct with fixes." and rates two of
  its findings major. The row does mention the two major corrections, so only the quoted
  verdict is wrong.

### 3c. Does each row of the table of Section 9 describe what its script does?

All six scripts and both test files read.

| Row | Finding |
|---|---|
| 1 `smoke.py` | Right in substance: nine hand-checkable cases (levels 1 to 3) through `brute_force`, `decide`, `decide_fast`, and the fillings of `solve` and `solve_fast` checked by the definition; six level-2 examples through the same and through `printed_level2` and `thesis_level2`. "the six examples of Section 6": five are in Section 6, the sixth is the round-1 referee's (T5). A wrong comment in the script (line 55: "105 + 100") does not affect the test |
| 2 `fast_unit.py` | Right: bases 2 to 6 and all six shapes for Lemma 5; all 125 patterns (written / levels 1 to 4), levels 1 to 4, bases 2 to 9 for the behaviours. One weakness the row does not show: the test imports `SIGN` from `bookworm/fast.py` and uses it on both sides, so a wrong sign convention is invisible to it (mutant W5 below) |
| 3 `exhaustive_small.py` | Right, including the top cell. Not said: it compares answers only (`decide`, `decide_fast`); no filling is checked in this run. And at level 3 the Section 5 algorithm only uses beta_2, so the base-8 family meets at most 25 pieces, not 29 (`text_widest_exhaustive_output.txt`); the script's own docstring suggests otherwise. The note's row makes neither claim |
| 4, 5 `crosscheck.py` | Right in every clause (uniform base before rejection at 60,000 fillings; both fillings checked by the definition; the separately coded programs only for top cell 0 or 1 and levels 2 to 4) |
| 6 `fast_crosscheck.py` Parts 2, 3 | Right. "with a second generator": it is a copy of the generator of `crosscheck.py` with another seed, alternating random cells and erased additions; "another seed and mix" would be more exact. Part 3: 1 to 6 columns, bases 11 to 60, fillings checked by `exactly_one_statement` (Section 4), at level 1 by `is_valid`: as the row says |
| 7 Part 5 | Right: bases from 61 to 2^1100 + 999, 1 to 12 columns, levels 1 to 5, 30 percent of the instances with written digits from {0, 1, n-2, n-1}; answers compared, fillings checked crosswise |
| 8 Part 4 | Right (N1 closed). "the returned filling checked with the same code" and "A timing and consistency check only" are honest |
| 9 published algorithms | Right |
| 10 `scaling.py` | Right |
| "What the checks do not cover" | "no program that follows the definition can run there [bases above 60]": too strong. With few blanks it can and did: the audit's family E compared both answers with the definition for bases 11 to 300 with at most 3 blanks (5,000 instances). True is: none of the project's scripts does, and none can with many blanks. **Issue N3 (wording)**; the same sentence is in AI_USE_LOG.md |

### 3d. The last row of the table (planted errors)

The row: "five small changes to `bookworm/fast.py`, one at a time, in a scratch copy | run by
hand on 24 Nov 2026 (the audit of Section 10 did a similar test with six) | the four that
change answers (two wrong signs, an off-by-one, a dropped case) are each caught by
`fast_unit.py`, `smoke.py` and `exhaustive_small.py`; the fifth (cap 3 instead of 2) is not a
bug, since any cap of at least 2 is correct".

What I can and cannot check. There is no script and no log of the author's test, so the row
cannot be verified as such. It can be compared with two referee tests whose scripts and logs
exist: the first attempt's (`text_mutation_make.py`, `text_mutation_output.txt`, read) and
ten further changes made in this attempt (`text_mutation_make2.py`,
`text_mutation_output2.txt`). Together: 20 single-line changes to `fast.py` that change
answers (10 in each test), plus the cap-3 change and an unchanged control.

| Script | catches (of 20 answer-changing changes) | misses |
|---|---|---|
| `fast_unit.py` | 17 | O3, O4 (off-by-one in the interval of step 2 of `solve_fast`, which this test does not call), W5 (sign of the sum cell: the test imports `SIGN` from the code under test) |
| `smoke.py` | 13 | W4, D1, D2, D3, D6, D7, D8 (a wrong sign and six dropped cases in `lift` / `capped_hits`) |
| `exhaustive_small.py` | 17 | D6, D7, D8 (one of the four cut points of the proof of Lemma 6 dropped: `hi - dlo + 1`, `lo - dhi`, `hi - dlo`) |
| at least one of the three | 20 | none |
| all three | 10 (W1, W2, W3, O1, O2, D4, D5, D9, D10, D11) | 10 |

The three changes that pass both `smoke.py` and all 110,032 exhaustive instances do change
answers:

* D7 (`lo - dhi` dropped): wrong on 57 of the 12,288 instances of base 3 with two columns at
  level 1 and on 384 of 62,500 at level 2; smallest: base 3, `01 + _2 = 1_0` (columns
  (1, 2, 0), (0, _, _), top 1; it has the solution 01 + 22 = 100 and the changed program says
  no). `crosscheck.py 4000 1` reports 47 problem lines.
* D8 (`hi - dlo` dropped): `crosscheck.py 4000 1` reports 22 problem lines (none at level 1;
  smallest seen: base 5, columns (2, B2, 1), (B1, B2, B1), top 0, level 2). Not caught on base
  3 with two columns.
* D6 (`hi - dlo + 1` dropped): passes `crosscheck.py 4000 1` and `4000 7 planted` (26,000
  instances, 0 problems); wrong on 2 of about 8,600 instances of `fast_crosscheck.py 1500 3`
  (base 24, five columns, level 4, Part 3; base 2,739, six columns, level 4, Part 5).

Why the exhaustive run misses them: for bases 3, 4, 5 and 8 it has one column only, so a
carry of 1 never enters a column that has blanks (only the boundary column); two columns
exist only for base 2, where the pieces of chi are adjacent. This is the weakness the audit
described (its issue 17), still present after the families were extended.

* **N4 (minor, Section 9, last row and row 3).** (i) The wording "the four that change answers
  ... are each caught by `fast_unit.py`, `smoke.py` and `exhaustive_small.py`" is consistent
  with `text_mutation_output.txt` only in the weak sense that such changes exist (10 of the 20
  are caught by all three). As a description of what the scripts can do it is misleading:
  10 of 20 answer-changing changes are missed by at least one script, `smoke.py` misses 7,
  and three pass the whole exhaustive run. (ii) "the audit of Section 10 did a similar test
  with six": the audit had seven changes (five in `fast.py`), and its finding was the
  opposite for one of them, a wrong sign that `exhaustive_small.py` did not notice. (iii) The
  cap-3 change is reported by `fast_unit.py` (the stored behaviour differs from the
  definition) and by nothing else; "not a bug" is right for the answers.
  How the two tests should be described together: "Planted errors. Five changes by the
  author (by hand, no log) and 20 answer-changing single-line changes by the round-3 referee
  (logs in `verification/round3/text_mutation_output*.txt`). Every one is caught by at least
  one test script: `fast_unit.py` catches 17 of the 20 (all that are in the code of Lemmas 5
  and 6), `exhaustive_small.py` 17, `smoke.py` 13. Three dropped-case faults in the
  construction of Lemma 6 pass `smoke.py` and all 110,032 exhaustive instances; they are
  caught by `fast_unit.py` and by the random runs. So the safeguard for Section 5 is the unit
  test of the two lemmas plus the random comparisons, not the exhaustive run."
  Suggested change to the script: add base 3 with two columns (levels 1 and 2, 74,788
  instances; it catches D7) to `exhaustive_small.py`, and let `fast_unit.py` define its own
  signs.

## Check 4. Whole-note read-through

Read once more from the title to the references, after the checks above.

**Theorem statements against proofs.**

* Theorem A0 against Section 4: consistent (C_2 = 2 x 9 x 2^2 = 72 with |Q_0| read as 2;
  C_3 = 4,782,969).
* Theorem A against Section 5: consistent. Every clause has its place in 5.5: the answer
  (Corollary), the filling for k >= 2 and for k = 1 ("Returning a filling"), "integers of
  O(log n) bits" (the new remark; T9), subtraction (Section 4.5, a relabelling of rows that
  does not touch Section 5). D_k is named and never written down (part of T7); the phrase
  "arithmetic operations on integers of O(log n) bits" covers the part of the work that
  depends on n, the rest (states, behaviours) is hidden in D_k. Acceptable, but the theorem
  would be clearer as "O(D_k m) steps, each either an operation on integers of O(log n) bits
  or an operation on objects whose size depends on k only".
* I found no error in a proof. The only proof text that is new in v0.3 is the paragraph
  "Size of the numbers" (correct; T8, T9).

**Cross-references.** All checked: Sections 4.5, 6, 6.3, 7, 8, 9, 10; Lemmas 1 to 6; facts (i) to
(iv); formulas (1) and (2); "the remark after Lemma 6" (exists: "Size of the numbers", after
the paragraph on 469); "Part 5 of `fast_crosscheck.py`"; "rows 2 and 4 to 7" of the table
(= `fast_unit.py`, the two `crosscheck.py` runs, `fast_crosscheck.py` Parts 2, 3 and 5: the
right ones, see N4). Function names quoted in Section 9 exist in the code. No wrong reference.

**Symbols.** The old symbols of Section 5 (L, U, p, q for cell counts, h) are gone. New
clashes: T6. C_k now only means the constant of Theorem A0 (four occurrences, all right).

**Placeholders.** None left except the paragraph "Round 3" of Section 10 (to be replaced). No
"ROUND2", no "Theorem B". Two lines are over-long in the source (437 and 517); cosmetic.

**Claims stated more strongly than proved or checked.**

| Where | Claim | Finding |
|---|---|---|
| Section 6, first paragraph | "The results they are meant to prove are true" | T4 |
| Section 2, fourth bullet; Section 7 | "explicit and small bounds"; "any usable bound" | T7 |
| Section 9, last row | planted errors "each caught by" all three scripts | N4 |
| Section 9, "What the checks do not cover" | "no program that follows the definition can run there" | N3 |
| Section 9, Part 4 row | "at most 0.07 s" | N1, already corrected to "under 0.1 s" |
| Section 10, after the round-2 table | "Version 0.3 takes up all of these" | all but the remainders T1 to T6 |
| Section 6.1 | "(its Lemma 17) is correct; the round-1 referee checked it against enumeration" | supported for bases 2 to 7 by two referees, one of whom re-derived the cases; "for bases 2 to 7" would be exact |

* **T11 (wording, whole note).** The Status paragraph says the algorithms and proofs were
  written by an AI assistant. The body then speaks in the first person in five places ("I
  believe the claim is true", "I read it as 'path'", "my inference", "my transcription", "not
  known to me"). A reader of a course project will take "I" to be the student. Say once who
  "I" is, or write these sentences impersonally.

**Title.** "Level-k 'bookworm' addition puzzles are solvable in polynomial time, for every fixed
k": accurate for Theorem A (and for Theorem A0 in the paper's cost model).

**Status paragraph.** Accurate for version 0.3 as written: two rounds, four referees and a
literature check, no error found in the proofs, no human expert. "compared with the definition
on every small instance" means every instance of the families of Section 9, row 3. It must
be updated for round 3. Proposed content: "A third round (two referees) on the changes of
version 0.3 found no error in the proofs; the text referee found small remainders of five round-2 issues, two inexact sentences about
what the tests show, and that the description of
the planted-error test is too favourable."

## Check 5. README.md section and the last entry of AI_USE_LOG.md

(Both say that round 3 was running; ignored.)

### README.md, section 'Level-k "bookworm" addition puzzles are in P'

| # | Statement | Finding |
|---|---|---|
| R1 (minor) | "both algorithms agree with the definition on every instance tried (110,032 exhaustive small ones and 130,000 random ones; the second algorithm on 45,900 more, including bases above 2^1100 against a reviewer's own program)" | The sum is right (32,500 + 4,900 + 8,500). But of the 45,900 only 32,500 are compared with the definition; 4,900 are compared with the first algorithm (bases 11 to 60) and 8,500 with another implementation of the same algorithm. The sentence reads as if all were compared with the definition. The AI_USE_LOG entry has it right |
| R2 (minor) | "The published theorems themselves are true" | Stronger than the note: Section 2 says "I believe the claim is true", it rests on Theorem A, which no human has checked, and for the thesis's theorem (O(m log n) with the leading-zero rule) the note shows nothing (T4) |
| R3 (wording) | heading: "... are in P" | The result is for every fixed k (the table says so; with k in the input the note only has PSPACE). The round-1 referee asked for exactly this qualifier in the title of the note |
| R4 (wording) | "The level-2 algorithms printed so far" | The note now says "the two level-2 algorithms found in print"; a March 2025 talk is known by title only |
| R5 (wording) | "says 'yes' wrongly on 1.1 to 2.1 percent of the level-2 test instances" | True for three sets (base 2 with two columns, random, erased additions); on the five one-column families it is never wrong. "on 1.1 to 2.1 percent of three sets of level-2 test instances" |
| R6 (wording) | "Level 1 with counting is by three of the paper's authors (2024-2025)" | The 2025 thesis has one author |
| ok | 110,032; 130,000; "4 referees and a literature check"; "No answer and no erratum found on 24 Nov 2026; the authors have not been asked"; the seven commands and their durations (20 s, 5 min, 3 min, 10 min against 20 s, 263 s, 185 s, 617 s in the evidence files); file names | agree with the note and the evidence |

### AI_USE_LOG.md, entry "19-24 November 2026"

| # | Statement | Finding |
|---|---|---|
| L1 (minor) | "Every filling returned with a 'yes' was checked." | Not for the 110,032 exhaustive instances: `exhaustive_small.py` compares answers only. In `crosscheck.py` and Part 2 the fillings are checked by the definition, in Part 3 by the Section 4 algorithm (at level 1 by the rules), in Part 5 by the other program |
| L2 (minor) | "Two things in the first draft turned out to be wrong ... And it said a classical theorem about finite automata does not cover a base that is part of the input" | The second sentence was in version 0.2, not in the first draft: the remark on the classical theorem was added after the round-1 literature check and corrected by a round-2 referee |
| L3 (minor) | "For bases above 60 no program that follows the definition can run" | N3: it can with few blanks; the audit did it for bases 11 to 300 |
| L4 (minor) | "Planted-error tests: small deliberate bugs in the code are caught by the test scripts." | True as "by at least one of the test scripts" (20 of 20 in the round-3 tests). Not true script by script: three such bugs pass `smoke.py` and the whole exhaustive run (N4) |
| L5 (wording) | "found it in the authors' own 2024 report and 2025 thesis" | three of the seven authors; one. The note was corrected on this point, the log was not |
| L6 (wording) | "the explicit algorithms with small bounds" | T7 |
| L7 (wording) | "mistakes in the text and the code, all corrected in version 0.3" | all but the remainders T1 to T6 |
| L8 (wording) | "For the other references only bibliographic records or abstracts were retrieved" | Slightly less than what was done: Lemma 6.1 of Droste and Gastin was read in a preprint and entry L21 of the compendium was read (the reference list says so) |
| L9 (could not verify) | "Claude noticed this itself and added a second algorithm" | Version 0.1 did state the limitation. The round-1 referee's issue 2 also asked for the fix ("Better: prove the log n version") and probed it. Which came first cannot be decided from the files (`bookworm/fast.py` dates from about 18:09 on 24 Nov, the referee's probe from 18:04, its report from 18:22). If the second algorithm followed the referee's remark, the log should say so |
| ok | 29 candidates, about 15 problems, five agents (equal to `research/candidates/README.md`); 110,032; 130,000; 32,500; 4,900; 8,500; "bases with more than a thousand bits" (true since the rewrite; 2^1100 + 1 runs); the list of round-2 findings; "None found an error in a proof"; DBLP and Google Scholar; the "NOT verified" paragraph | agree with the note and the evidence |

## Verdict

**Correct with minor fixes.** No error found in a theorem or a proof. The one piece of
mathematics that nobody had reviewed, the paragraph "Size of the numbers" (Section 5.4), is
correct as stated and was confirmed from the definition and by an implementation of my own
for bases from 2 to 10^400 and levels up to 6. All round-2 issues were taken up; five of them
leave a small remainder (T1 to T6). Every number of the note equals its source (one timing that the
regenerated evidence file no longer supported was corrected by the author while this review
ran). The description of the planted-error test is more favourable than a larger test
justifies: three single-line faults in the code of Lemma 6 pass `smoke.py` and the whole
exhaustive run (they are caught by `fast_unit.py` and by the random runs).

## All issues, by severity

None fatal, none major.

Minor:

| # | Where | Issue | Suggested fix |
|---|---|---|---|
| N4 | Section 9, last row (planted errors); also row 3 | "the four that change answers ... are each caught by `fast_unit.py`, `smoke.py` and `exhaustive_small.py`" has no log and is not representative: of 20 answer-changing single-line changes, 10 are missed by at least one script, `smoke.py` misses 7, and 3 (dropped cut points in `lift`) pass `smoke.py` and all 110,032 exhaustive instances. "a similar test with six": the audit had seven and one real bug escaped the exhaustive run | text in check 3d; add base 3 with two columns to `exhaustive_small.py`; let `fast_unit.py` define its own signs |
| T2 | Section 6.3, "The counting argument that is needed is in the earlier report and thesis" | the report states the corollary without an argument; the argument is in the thesis (Section 3.1.4) | "is in the thesis (and the result is stated in the report)" |
| T4 | Section 6, first paragraph, "The results they are meant to prove are true (Section 6.3)" | not shown for the thesis's Theorem 4.2 in its own model (leading-zero rule; Section 8 lists restricted cells as open for Section 5); rests on Theorem A, unchecked by a human | "I believe the results are true in the paper's model (Section 6.3)" |
| T7 | Section 2, fourth bullet; Section 7, end of second bullet | "explicit and small bounds", "small number of states", "any usable bound": D_k is not explicit; the bounds are a tower in k, as Section 8 says | wording in check 2(a) |
| R1 | README.md, status cell of the first row | the 45,900 extra instances read as compared with the definition; only 32,500 are | split the three numbers as AI_USE_LOG does |
| R2 | README.md, second row | "The published theorems themselves are true" | "are believed true (the note proves level 2 in the paper's model)" |
| L1 | AI_USE_LOG.md, "Independent checks" | "Every filling returned with a 'yes' was checked": not in the exhaustive run | "in the random runs" |
| L2 | AI_USE_LOG.md, "What happened" | the wrong sentence on the classical theorem was in version 0.2, not in the first draft | say so |
| L3 | AI_USE_LOG.md, "What failed"; note Section 9 (N3) | "no program that follows the definition can run" above base 60 | "with many blanks" |
| L4 | AI_USE_LOG.md, "Planted-error tests" | see N4 | "by at least one of the test scripts; see round 3" |

Wording:

| # | Where | Issue |
|---|---|---|
| T1 | Section 1, last paragraph | "earlier texts by some of its authors ... state O(m log n)": only the thesis; the report says linear time |
| T3 | Section 7, third bullet | "is the completeness of EXISTS EXISTS! 3SAT": "follows from" (3-CNF versus arbitrary formulae) |
| T5 | Section 9, row 1 | "the six examples of Section 6": Section 6 has five |
| T6 | Sections 5, 6, 8 | symbol clashes: b (digit / behaviour value), t (top cell / integer / count), A and S (cell counts / Theorem A, blank A / statement S_j), "a addends" |
| T8 | Section 5.4, "Size of the numbers" | the step "no filling reaches the four numbers, hence beta_j is constant" needs one sentence (induction on j) |
| T9 | Section 5.5, step 1 and "Running time" | the bound 4n is proved for merged pieces; say "merged" in step 1 (without merging and with empty levels also processed, base 2 reaches 2n + 5 = 9 > 8 at level 6) |
| T10 | Section 7, second bullet | "(12,800 instances, bases 2 to 40, levels 1 to 3)": level 3 only up to base 12; 9,500 against the definition, 3,300 against the project's own program; the encoding also needs an end-of-column mark |
| T11 | whole note | first person in a text that says it was written by an AI |
| N2 | Section 10, round-2 table, second row | quoted verdict "Correct with minor fixes." is "Correct with fixes." in the report |
| N3 | Section 9, "What the checks do not cover" | "no program that follows the definition can run there": it can with few blanks (audit, family E) |
| R3 to R6 | README.md | heading without "for every fixed k"; "printed so far"; "1.1 to 2.1 percent of the level-2 test instances"; "three of the paper's authors (2024-2025)" |
| L5 to L8 | AI_USE_LOG.md | "the authors' own"; "small bounds"; "all corrected"; "only bibliographic records or abstracts" |
| - | `bookworm/restoration.py` line 360, `bookworm/tests/smoke.py` line 55, docstring of `exhaustive_small.py` | comments: "the earlier version"; "105 + 100"; "base 8 ... can need the largest number of intervals" (the run reaches 25, not 29) |

## Unresolved (could not fully verify myself)

* The author's planted-error test (five changes) has no script and no log.
* AI_USE_LOG.md, "Claude noticed this itself and added a second algorithm": the order of
  events relative to the round-1 referee's issue 2 cannot be established from the files (L9).
* The Schaefer-Umans compendium and Marx's paper were not opened by me; entry L21 is known
  to me only as quoted in `novelty_check.md`. Elgot's last page, the volume of the
  Trakhtenbrot translation and the number of Lemma 6.1 in the journal version are unverified.
* The Japanese texts were read by AI from the extracted text only (in this round not from
  page images). The translation of the pruning rule should be confirmed by a reader of
  Japanese.
* The bit-by-bit argument of Section 7 was re-derived by me by reasoning; program check by
  the round-2 reviewer for levels 1 to 3 only; no human check.
* I did not rerun the seven experiment scripts; I compared the first attempt's reruns with
  the evidence files by `diff` (as instructed) and the replaced `fast_crosscheck.txt` with the
  earlier file and with that rerun.
* The proofs of Sections 4 and 5 other than the new paragraph were read for consistency with
  the theorem statements, not re-checked line by line (rounds 1 and 2 did that).
* Whether the full-size `crosscheck.py 20000` runs would notice change D6 (I ran 4,000 per
  level: not noticed).
* No human expert has read the note.

## Checks performed

1. All issues of the three round-2 reports against note v0.3 and the code (47 rows); code
   defects re-tested (`text_code_fixes.py`).
2. New statements: Section 2 bullets against the sources; "Size of the numbers" read step by
   step and tested (`text_size_of_numbers.py`, `text_size_of_numbers_variant.py`); pieces per
   base (`text_pieces*`); all examples of Section 6 by hand and by program; Section 6.3 counts
   recomputed, including base 2 with three columns (`text_counts_6_3_three_columns.py`);
   quotations against the paper; theorem numbers and bounds against the Japanese texts;
   regular-languages paragraph by reasoning; references against `novelty_check.md`.
3. Every number of Sections 5.4, 6.3, 8, 9, 10 against the evidence files and the reports;
   all sums and percentages recomputed; `diff` of reruns; all scripts read against the table
   of Section 9; state-set sizes of the exhaustive run replayed
   (`text_widest_exhaustive.py`); 20 answer-changing planted changes against three scripts,
   three of them also against `crosscheck.py`, `fast_crosscheck.py` and base 3 with two
   columns (`text_mutation_output.txt`, `text_mutation_output2.txt`).
4. Whole-note read-through (theorems against proofs, cross-references, symbols,
   placeholders, strength of claims, title, Status).
5. README.md section and the last AI_USE_LOG.md entry, statement by statement.

## Files of this review (all in `research/bookworm/verification/round3/`)

First attempt (reused): `text_examples.py`, `text_examples_output.txt`, `text_pieces.py`,
`text_pieces_output.txt`, `text_pieces_threelevels_output.txt`, `text_counts_6_3.py`,
`text_counts_6_3_output.txt`, `text_mutation_make.py`, `text_mutation_run_one.sh`,
`text_mutation_output.txt`, `text_rerun_*.txt`, `text_code_fixes_output.txt`.

Second attempt: `text_report.md` (this file), `text_code_fixes.py`,
`text_code_fixes_output2.txt`, `text_counts_6_3_three_columns.py` and `..._output.txt`,
`text_size_of_numbers.py` and `..._output.txt`, `text_size_of_numbers_variant.py` and
`..._output.txt`, `text_widest_exhaustive.py` and `..._output.txt`, `text_mutation_make2.py`,
`text_mutation_output2.txt`. The scratch copies with planted changes are outside the project
(session scratch folder) and are not needed again.
