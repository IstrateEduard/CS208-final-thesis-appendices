# Round 2 referee report, lens: Section 5 (Theorem A, the digit-free algorithm)

Note reviewed: `research/bookworm/bookworm_in_p.md`, draft v0.2. Date of review: 24 November 2026.
Reviewer: AI referee (Claude), adversarial brief. Not a human expert.

## Verdict

**Correct with minor fixes.** I found no error in the mathematics of Section 5 (5.1, 5.2,
Lemma 4, Corollary, Lemma 5, Lemma 6, 5.5) and no instance on which the algorithm of
Section 5 gives a wrong answer or a wrong filling, in my own implementation or in
`bookworm/fast.py`. I found:

* one sentence of Section 5.4 that is false as written ("In the experiments no column needed
  more than 21 pieces"; the true maximum is 29, and the note's own experiment run contains
  153 instances above 21);
* three places where `bookworm/fast.py` does not deliver what the text of Theorem A says
  (crash for bases of 2^1024 and more; no filling returned at level 1; running time
  quadratic in the number of columns);
* a few statements that are true but need one more sentence.

Nothing I found changes Theorem A.

## Order of work (as asked)

1. Read the note in full.
2. Looked at `research/bookworm/verification/ref_impl.py` (round-1 referee; Section 4 and the
   definition only) to use its instance format.
3. Wrote my own implementation of Section 5 from the text of the note
   (`section5_impl.py`) and ran tests (a), (b), (c), (d) and the piece-count probe
   **before opening `bookworm/fast.py` or `bookworm/tests/fast_unit.py`**.
4. Then read `bookworm/fast.py`, `bookworm/tests/fast_unit.py`, the head and Part 4 of
   `bookworm/experiments/fast_crosscheck.py`, and the outputs in `evidence/bookworm/`.
5. Ran tests (e), (f) and the code-versus-text probes.

My implementation uses Python integers only (infinite end points are `None`), keeps the
filling by back-pointers, and returns a filling at level 1 too.

## 1. Section 5 statement by statement

"Tested" means: against enumeration of digits, numbers below. P = proved in the note as
written; S = true but needs another sentence; F = false.

| Statement | Verdict | Remarks |
|---|---|---|
| 5.1: column allows (c,c') iff e = n c' - c; values 0, -1, n, n-1 are four different numbers because n >= 2 | P | -1 < 0 < n-1 < n needs exactly n >= 2. For n = 2 they are -1, 0, 1, 2 (adjacent, no gap; chi then has 6 pieces, not 7). |
| 5.1: at most one pair, depends only on e | P | |
| 5.1: boundary column | P | Not mentioned in 5.1, but nothing special is needed: its e is -t with 0 <= t <= n-1, so only e = 0 (pair (0,0)) and e = -1 (pair (1,0)) can occur and c' = 0 is automatic. Lemma 4 tested on boundary columns too. |
| (2): r, L, U | P | d(w) takes values in [L, U]. |
| 5.2: definitions of beta_j, T_j | P | The domain of beta_j ("each value b of beta_{j-1}") depends on the column; T_j only uses the values with beta(b) > 0, so this is harmless. One sentence would help. |
| Lemma 4 | P | Proof checked line by line, including the product half of (1): cap(sum_c q_c N_c) = cap(sum_c q_c cap(N_c)) uses cap(xy) = cap(cap(x)cap(y)) and the sum rule. Tested **as stated**: 315,444 statements step_j(g,i,u) = T_j(beta_j(x(u)))(g), j = 1..4, bases 2..7, all patterns of cells, ordinary and boundary columns, all 9 states for j = 1 and reachable plus arbitrary random states for j >= 2 (left side: digit-enumerating `ref_impl.Tower.step`; right side: my T_j and my pieces): 0 failures. |
| Corollary | P | Tested as stated: the sets R_i of Section 4.4 (by enumeration of digits) and of Section 5 are equal column by column on 12,000 random instances, levels 2..5, bases 2..11 (largest R_i seen: 104). |
| Lemma 5, statement | P | See below. |
| Lemma 5, facts (i)-(iv) | P | Each checked by hand and by enumeration for all 6 shapes of blank cells, bases 2..12. In (iii) for r = 3 all three pairs of cells must be used; the text does ("every pair of its cells"). |
| Lemma 5, case analysis | P | The three cases cannot conflict: x = lo-U together with x > hi-L would need lo-hi > U-L >= 0. x = lo-U and x = hi-L at once forces lo = hi and r = 0, where the value 1 is right. r = 1, n = 2 (U-L = 1) is right. Infinite lo or hi: the corresponding end value never occurs and "lo < hi" holds. |
| Lemma 6: beta_0 has at most 7 pieces | P | 6 for n = 2, 7 for n >= 3. |
| Lemma 6: set of start points lo_p-U, lo_p-U+1, hi_p-L, hi_p-L+1 | P | All four are needed: with only lo_p-U and hi_p-L+1 my implementation becomes wrong (mutation M9, first failure base 3, column (B1,B1,B1), top 1, level 2). |
| Lemma 6: at most 4M+1 pieces | P | |
| Lemma 6: a level without blanks does not add pieces | P | Checked: 2,048 (base, pattern, level) cases, the pieces are identical and the value is "1 on beta_{j-1}(x)". |
| Lemma 6: bound 469 | P | Safe and very loose. Largest number of maximal pieces for any pattern and any base: 29 (Section 4 of this report). |
| Lemma 6: "number of arithmetic operations bounded by an absolute constant" | S | True for additions and comparisons of integers (at most 4*469 start points, at most 469*469 evaluations of Lemma 5; measured: at most 1,252 evaluations of Lemma 5 per column for beta_3, identical for every base >= 8). But the construction also has to group the pieces by their value b_p, i.e. test behaviours for equality. These are nested finite objects, not integers; their size is bounded in terms of the level (constant if values are replaced by indices). Say so. |
| 5.4: "In the experiments no column needed more than 21 pieces." | **F** | See Section 4 of this report. |
| 5.5 step 2 | P | By fact (i) the set {x_i + d(w)} is exactly the integer interval [x_i+L, x_i+U]. Shrinking or enlarging it by one makes the algorithm wrong (mutations M5, M6). |
| 5.5: correctness | P | Follows from the Corollary. |
| 5.5: returning a filling | S | Correct for k >= 2 (tested, both implementations). For k = 1 there are no sets R_i; Section 4.4 says "keep one valid partial filling per carry", which in Section 5 needs the sentence "for the pair (c,c') take digits with signed sum n c' - c - x_i, which lies in [L, U] iff beta_1(x_i)((c,c')) > 0". My implementation does this; `bookworm/fast.py` returns no filling for k = 1. |
| 5.5: "integers of absolute value at most 4n" | P | Measured: every end point of every piece, for every pattern and level, has absolute value at most 2n; start points at most 2n+1; x_i+L and x_i+U lie in [-(n-1), 2(n-1)]. |
| 5.5: operation count independent of n | P | Measured for `bookworm/fast.py`: number of evaluations of the Lemma 5 formula per column is the same for n = 10, 100, 10^6, 10^18, 10^100, 2^521-1 (it is smaller for n < 8, where pieces coincide). |
| 5.5: "O(C_k m) operations ... C_k depending only on k" | S | True. What C_k contains: at most k applications of Lemma 6 per column (an absolute constant each, plus equality tests of behaviours whose size grows with k), at most 469 values b times |Q_{k-1}| states, and the cost of evaluating T_{k-1}, which recurses through all lower levels. Most of the work is on finite objects (states, behaviours), not on integers; the sentence "operations on integers of O(log n) bits" covers only the part that depends on n. C_k is not the C_k of Theorem A0; the note does not say that it is, but uses the same letter. |

### Lemma 5 against enumeration and against an exact formula

* Enumeration: bases 2..7, all six shapes (p,q), lo in {-inf} + [-3n-4, 3n+4], hi in
  [-3n-4, 3n+4] + {+inf}, all x in [-3n-4, 3n+4]: **1,171,314 cases, 0 mismatches**.
* Huge bases (8, 9, 50, 1000, 10^6, 10^12, 10^18, 2^60-93, 2^64+13, 10^30+57, 10^100,
  2^521-1): an exact count of the fillings by inclusion-exclusion (a closed form that does
  not use Lemma 5; itself checked against enumeration on 267,420 cases) with lo, hi on and
  next to all multiples of n-1 and n, x at both end values, next to them and inside:
  **2,564,223 cases, 0 mismatches**, for my formula and for `bookworm.fast.capped_hits`.

## 2. Does `bookworm/fast.py` implement Section 5 as written?

Yes in substance: `base_pieces` is chi, `capped_hits` is Lemma 5 word for word, `lift` is
the construction in the proof of Lemma 6, `Fast.apply` is T_j, `solve_fast` is 5.5.
Its pieces are **identical** to those of my implementation (same lists of end points and
values) in all 33,125 (base, pattern of cells with levels 0..4, level 0..4) cases tried,
bases 2..40, 63..65, 100, 257, 1000 and eight bases from 10^6 to 2^521-1.

Differences between text and code:

1. **Float infinity: the code fails for bases of 2^1024 and more.** `INF = float("inf")`;
   in `lift` and `capped_hits` the expressions `lo - U` and `hi - L` are evaluated with
   lo = -INF or hi = INF, which converts the integer U or L to a float. Instance:
   base n = 2^1024 + 1, level 3, columns (least significant first) (B2, 5, B1),
   (n-1, B1, B3), top cell written 0. `solve_fast` raises
   `OverflowError: int too large to convert to float`; my implementation answers "no".
   Up to 2^1023 + 1 both answer "no". (At level 2 the problem does not show, because at
   level 1 the two infinite pieces have value "none" and are dropped.) The comment
   "never rounds a finite value" is true; the failure is a conversion, not a rounding.
   Log: `section5_logs/bigbase2.txt`.
2. **No filling at level 1.** For k = 1 `solve_fast` returns `(answer, None)`. Theorem A
   says "When the answer is yes, a suitable filling of the level-k blanks is returned" for
   every k >= 1. (The evidence file agrees: "Part 2, level 1: ... returned fillings checked
   by the definition: 0".)
3. **Running time quadratic in the number of columns.** For every new state `solve_fast`
   copies the whole filling built so far (`g = dict(how)`). Base 10^18, level 3, a level-3
   blank in every column: 16,000 columns 3.1 s, 32,000 columns 12.5 s (time per column
   doubles when m doubles); my implementation with back-pointers: 0.10 s and 0.16 s. The
   text ("remember for each element of R_i one piece per column") is fine and can be done in
   O(m); the code does not realise the bound O(C_k m). Log: `section5_logs/scale.txt`.
4. Levels without blanks: the code does not relabel the pieces but runs `lift` with r = 0.
   The result is the same (checked).
5. The code merges neighbouring pieces with equal value; the text does not say so. Harmless.
6. "none" at level 1: dropped, as in the text. From level 2 on the all-zero behaviour is
   kept as an ordinary value, as in the text. (Dropping it there as well would also be
   correct: variant M8 gives the same answers on 26,000 instances. So this is a choice, not
   a necessity.)
7. Top level, boundary column, k = 1 (apart from point 2): as in the text.

## 3. My own implementation and its tests

Files: `section5_impl.py` (implementation, definition by brute force, beta by
enumeration), `section5_test_abcd.py`, `section5_test_d2.py`, `section5_test_ef.py`,
`section5_test_lemma4.py`, `section5_test_unique.py`, `section5_mutation.py`,
`section5_pieces_probe.py`, `section5_misc.py`, `section5_replay_pieces.py`; logs in
`section5_logs/`.

| Test | What | Result |
|---|---|---|
| (a) | Lemma 5 against enumeration, bases 2..7 | 1,171,314 cases, 0 mismatches |
| (b) | pieces of beta_j against the definition 5.2 by enumeration: every pattern of cells with levels 0..4 (125 patterns), j = 0..4, bases 2..7, every x in [-4n-6, 4n+6], with and without merging | 367,500 cases, 0 mismatches |
| (c1) | whole algorithm against the definition, exhaustive: base 2 one column (levels 1..4) and two columns (1..3), base 3 one column (1..4) and two columns (1..2), base 4 one column (1..3); top cell 0, 1 or a blank of any level. My brute force also compared with `ref_impl.bf_literal` on all of them | 180,526 instances, 0 mismatches; 101,762 returned fillings (level 1 included) all correct by the definition; the two brute forces never disagree |
| (c2) | random and planted instances, levels 1..4, bases 2..12 (all eleven bases, about 2,700 to 3,900 each), 1..4 columns, against the definition; two seeds | 72,000 instances (44,728 yes), 0 mismatches; 44,728 fillings all correct |
| (d) | against the digit-enumerating Section 4 implementation of the round-1 referee (`ref_impl.Tower`), bases 13..80, levels 1..4, 1..5 columns, half of them with digits from {0,1,2,n-3,n-2,n-1,n/2}; two seeds | 6,000 instances (2,907 yes), 0 mismatches; every filling accepted by `Tower` |
| (d2) | the same with a column of three blanks in bases 41..80 (my implementation and `bookworm.fast`) | 1,253 instances (632 yes), 0 mismatches |
| (e) | my implementation against `bookworm.fast.solve_fast`: bases 10^6, 10^12, 10^18, 2^60-93, 2^64+13, random 60-bit, 10^30+57, 10^100, 2^521-1 and 2..200; 1 to 60 columns (3 percent with 300 or 1,000); levels 1..5; blanks of all levels; fillings checked crosswise | 30,000 instances (10,570 yes), 0 different answers; all 10,570 of my fillings accepted by `bookworm.fast`; all 6,587 fillings of `bookworm.fast` (levels >= 2) accepted by my implementation |
| (f1) | adversarial, bases 2..40: written digits chosen so that x_i, x_i+L or x_i+U is an end point of a piece of beta_{k-1} or one next to it, or one of -1, 0, n-1, n or next to them; mine and `bookworm.fast` against `ref_impl.Tower`, and against the definition when small | 6,000 instances (2,157 yes), 0 mismatches; 4,844 also against the definition, 0 mismatches |
| (f2) | the same generator with huge bases, mine against `bookworm.fast`, fillings crosswise | 30,000 instances (6,721 yes), 0 different answers, 0 rejected fillings |
| (f3) | every one-column instance (every written digit, so e takes every possible value), bases 2..9, levels 1..4 (level 4 up to base 6), top 0, 1 or blank: mine and `bookworm.fast` against the definition | 73,048 instances, 0 mismatches |
| exact | beta_j at huge bases against exact counting over the pieces of beta_{j-1} (inclusion-exclusion), at all end points +-2 and random points, all patterns, j = 1..3 | 72,247 points, 0 mismatches |
| unique | uniqueness test and the statements S_j, digit-free, against counting / brute force / `bookworm.fast` | 8,000 + 6,000 + 6,000 instances, 0 mismatches |
| mutation | do the tests notice small errors? Seven planted errors in Lemma 5, in the start points and in step 2 | each is caught (74 to 11,790 wrong answers out of 26,000); two changes turned out to be equivalent to the original (dropping dead behaviours from level 2 on; skipping a written-0 boundary column) |

No disagreement of any kind was found, so there is no instance to report under
"disagreements".

What these tests do not show: for bases above 80 no digit-enumerating program can run, so
there the evidence is (1) the proofs, which do not depend on the base, (2) two digit-free
implementations written independently that agree on 66,000 instances and on all pieces,
(3) exact counting for Lemma 5 and for single values of beta_j.

## 4. The bound of Lemma 6

Number of maximal intervals on which beta_j is constant (this is the smallest possible number
of pieces), maximum over all 64 patterns of cells with levels 0..3 and all j <= 3:

| base | 2 | 3 | 4 | 5 | 6 | 7 | 8 and every larger base tried |
|---|---|---|---|---|---|---|---|
| largest number of pieces | 9 | 13 | 17 | 21 | 25 | 27 | 29 |

Bases tried: 2..40, 64, 100, 101, 1000, 10^6, 10^12+39, 10^18, 2^60-93, 10^30. The maximum 29
is reached exactly by the columns whose three cells are blanks of three different levels
(beta_3). The construction of the proof without merging gives at most 33. `bookworm.fast`
gives the same numbers (its lists of pieces are identical to mine).

* **469 is safe** (by a factor of 16). The proof's count is correct; it is loose because the
  4M start points of different pieces mostly coincide.
* **"At most 21" is the maximum for bases up to 5 only**, which is what
  `bookworm/tests/fast_unit.py` runs (bases 2, 3, 4, 5). It is not a bound. Concrete
  instances, statistic `max_pieces` reported by `bookworm.fast.solve_fast` itself:
  base 6, level 4, columns (B1, B2, B3), (1, 0, 1), top 0: 25; base 7: 27; base 8, 10, 60,
  10^18: 29.
* The sentence of Section 5.4 is also false about the note's own experiments. I replayed the
  instance stream of `bookworm/experiments/fast_crosscheck.py 10000 3` (same generator, same
  seed; the replay reproduces the yes-counts of `evidence/bookworm/fast_crosscheck.txt`
  exactly: 7918, 6627, 5734, 1288, 1095, 735, 518, 105) and recorded `max_pieces`:
  Part 2 level 3: up to 25 (11 instances above 21), Part 2 level 4: up to 29 (7 instances),
  Part 3 level 3: up to 25 (76 instances), Part 3 level 4: up to 29 (59 instances).
  First such instance of the run: base 10, level 3, one column (B2, B1, B1), top written 1.
  The script prints the statistic only in Part 4, where it is 7.

Suggested replacement: "The largest number of pieces found for any column is 29 (reached for
every base from 8 on by a column with blanks of three different levels)."

## 5. Further remarks (outside Section 5, seen on the way)

* Section 8: "in the experiments of Section 9 the sets R_i never had more than 19 elements".
  In the same replay the widest set is 21 (Part 3, level 3) and 25 (Part 3, level 4). In my
  Corollary test the largest R_i was 104 (levels up to 5).
* Section 9, row on `fast_crosscheck.py`: "against the definition (bases 2 to 10)". Part 2 of
  the script draws the base from [2, 2, 3, 3, 4, 5, 10]; bases 6 to 9 never occur there.
* Part 4 of that script (huge bases) only meets columns with at most 7 pieces, because about
  two cells per instance are blank. It says itself that it is not an independent check. Tests
  (e), (f2) and "exact" above now cover huge bases with all patterns of cells.

## 6. Unresolved

* No formal (machine-checked) proof; I checked the proofs by reading and the statements by
  the tests above.
* For bases above 80 there is no comparison with a digit-enumerating program (see end of
  Section 3).
* Levels above 5 were not run for Section 5 (levels 1..5 were).
* Subtraction (Theorem A, last sentence) was not tested; it is the relabelling of 4.5.
* I did not derive an explicit value of C_k for Theorem A.
