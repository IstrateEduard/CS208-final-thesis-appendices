# Round 3, lens "the rewritten code": report (second attempt)

Scope: bookworm/fast.py (v0.3 rewrite), bookworm/restoration.py::solve (back-pointers, both branches),
re-tests against programs that are not bookworm/fast.py, sizes of numbers, performance, reproduction
of the tests and of evidence/bookworm/.

Status: COMPLETE (all five checks done; summary at the end). Each numbered check was appended when it was finished.

Plan
1. Static reading of bookworm/fast.py against Section 5 of the note, and of restoration.solve.
2. Summary of code_logs/code_exhaustive.log (first attempt) and re-run of the level-1 families
   plus a sample of the others after change (1) to restoration.solve.
3. code_test_random.py in the modes small / mid / huge / level1 / affine; logs in code_logs/.
4. Sizes of numbers (new paragraph of Section 5.4) on an instrumented in-memory copy of fast.py;
   summary of code_perf.log; new timing of restoration.solve at level 1; memory of the cache.
5. bookworm/tests/smoke.py, bookworm/tests/fast_unit.py, bookworm/experiments/exhaustive_small.py
   against evidence/bookworm/.

Files of this lens: code_*.py and code_logs/ in this folder. Scripts code_common.py,
code_test_exhaustive.py, code_test_random.py, code_perf.py, code_perf2.py were written by the first
attempt of this referee (cut off); I read each before using it.

## Check 1. Static reading of bookworm/fast.py and of restoration.solve  (DONE)

Method: read all 288 lines of bookworm/fast.py against Sections 5.1 to 5.5 and all of
restoration.solve; then backed the reading with code_static_probe.py (log:
code_logs/code_static_probe.log), which compares each function with enumeration of digits
written in that script.

Statement by statement (no error found):

| Function | Note | Finding |
|---|---|---|
| base_pieces | 5.1, chi | Pieces (-inf,-2] none, {-1} (1,0), {0} (0,0), [1,n-2] none (left out when n = 2), {n-1} (1,1), {n} (0,1), [n+1,inf) none. 6 pieces for n = 2, 7 otherwise. Correct. |
| capped_hits | Lemma 5 | Same five cases. The tests `x == t1` and `x == t4` can both be true only if lo = hi and r = 0 (then 1 is right); with an infinite end the "in between" branch returns 2 for r = 1, which is right because n >= 2. None is always tested before arithmetic. 93,276 cases (bases 2 to 5, all shapes, finite and infinite ends) equal to enumeration. |
| lift | Lemma 6 | Break points lo-dmax, lo-dmax+1, hi-dmin, hi-dmin+1; each interval is evaluated at its first element (the leftmost at its last), which is what the proof allows. "none" is dropped at level 1 only. Neighbours with equal value are merged. |
| value_at | | Binary search for the first piece whose upper end is None or >= x; ends inclusive everywhere. |
| _level_shape, _digits_for | (2), fact (i) | dmin, dmax as in (2). _digits_for returns digits in 0..n-1 with the requested signed sum for every attainable sum and raises AssertionError for every unattainable one (588 cases, bases 2 to 7). |
| Fast.profile | 5.5 step 1 | x_i from written digits only; levels 1..k-1 are lifted (level 1 when k = 1). Against the definition of beta_j by enumeration: all 343 patterns of cells with levels up to 6, bases 2 to 5, j = 1..6, every x in [-2n-4, 2n+4]: 189,336 cases, all equal; pieces always a sorted partition with merged neighbours. |
| Fast.apply | T_j | T_1 and T_j as printed; incremental capping equals the cap of the sum. The memo never stores None. |
| solve_fast, k = 1 | 5.5 | `example` maps a reachable carry to a node; `None` is the node of the empty filling and is tested with `in`, never used in arithmetic. If beta_1(x_i) is positive on (c, c') then some filling has x_i + d(w) = n c' - c, so the sum passed to _digits_for is attainable, and the stored node is a valid partial filling ending with carry c' (induction over columns). Back-pointers carry (parent node, column index, digits of that column). |
| solve_fast, k >= 2 | Corollary, 5.5 | For every piece that meets [x_i + dmin, x_i + dmax] one point of the intersection is chosen and digits with that sum; R_i as in the Corollary. Non-adjacent pieces with equal value give duplicate options, harmless. |
| exactly_one_fast | Lemma 3, 4 | Fast(inst, j+1) so that the profile is beta_j; correct. |
| _rebuild, statistics | | Correct. `max_pieces` is the maximum over beta_1..beta_{k-1} only (not beta_k), `widest_reachable_set` is 1 at level 1. |
| restoration.solve, k = 1 | 4.4 | ROOT = -1 is only ever compared, never used as an index (the last column always creates a node >= 0). Fillings contain every level-1 blank. |
| restoration.solve, k >= 2 | 4.4 | Back-pointers end at None; correct. |

Edge instances (code_static_probe.py part D), both programs, k = 1, 2, 3, against my own
evaluation of the definition: no blank at all (valid / invalid / with and without final carry),
top digit 2, zero columns, unsolvable, all-blank base 2, k above the largest level: 32 cases,
all answers right; the filling is `{}` (not None) for a yes-answer without level-k blanks and
None for every no-answer, in both programs.

Number of pieces of beta_3 over all patterns (program, no enumeration): 9, 13, 17, 21, 25, 27
for bases 2 to 7 and 29 for bases 8 to 12, 10^6, 10^18, 10^30, 2^2000+1. Agrees with Section 5.4.

Issues from check 1 (none affects a claim of the note):

- C1 (minor, bookworm/fast.py line 162/172, `self.profile_cache[col]`): the cache is keyed by
  the whole column including its written digits, although the pieces depend only on which cells
  are blank and at which level (at most (k+1)^3 patterns). With large random digits every column
  is a new key, so `lift` is recomputed for every column and all piece lists are kept. Linear in
  the number of columns, so not against Theorem A; see check 4 for the measured memory.
- C2 (minor, input validation): both programs rely on `assert` for `max_level(inst) <= k` and do
  not check that written digits are below the base. Under `python3 -O`,
  `solve_fast(make(10, [(B(2), D(1), D(1))]), 1)` returns `(True, {})` (the level-2 blank is
  silently read as 0). With a written digit >= base, `make(2, [(D(3), D(3), D(0)), (D(0), D(0), D(1))], D(1))`:
  brute_force says True, solve_fast says (False, None), restoration.solve raises IndexError
  (line 240). Such inputs are outside the definition; a clear error would be better.
- C3 (wording, bookworm/fast.py docstring of solve_fast / Section 5.5 "Returning a filling"): the
  note says the digits are chosen "at the end" by going back through the columns; the program
  chooses digits for every piece of every column on the way (up to 29 per column) and only
  follows pointers at the end. Same result, constant factor only.

## Check 2. Exhaustive families  (DONE)

Script: code_test_exhaustive.py (first attempt; read before use). For every instance of a family it
compares solve_fast and restoration.solve with my own evaluation of the definition
(code_common.my_brute: all valid fillings by search, then the quantifiers one by one) and with the
round-1 referee's bf_grouping; every returned filling is checked for structure (exactly the
level-k blanks, digits in range) and then with integer arithmetic (level 1) or my_statement
(S_{k-1}, levels >= 2); exactly_one_fast is compared with my_statement. Nothing of fast.py is
used for checking.

First run (code_logs/code_exhaustive.log, before change (1)): 45 families,
**3,060,065 instances, 1,282,453 yes; 1,282,453 fillings from solve_fast and 1,282,453 from
restoration.solve, all correct; 0 wrong answers of either program, 0 disagreements between the
two brute forces, 0 wrong uniqueness answers.** Families: bases 2 to 9 with one column at
levels 1 to 4; base 2 with two columns (levels 1 to 4) and three columns (levels 1, 2); base 3
with two columns (levels 1 to 3) and three columns (level 1, every third instance); base 4 with
two columns (levels 1, 2); base 5 with two columns (level 1).

Re-run after change (1) (code_run_exhaustive_rerun.sh, code_logs/code_exhaustive_rerun.log;
only change to the script: 4 worker processes instead of 8): all 14 level-1 families
(810,523 instances, 156,443 yes) and 6 families with k >= 2 (base 2 one column level 4, base 9
one column level 3, base 2 two columns levels 2 and 3, base 3 and base 4 two columns level 2);
together 20 families, 1,285,125 instances, 334,870 yes, 334,870 + 334,870 fillings.
**Every line is identical to the first run; 0 problems.** So the new k == 1 branch of
restoration.solve returns a valid filling for every yes-instance of the level-1 families.

Issues from check 2: none.

## Check 3. Random tests, five modes  (DONE)

Script: code_test_random.py (first attempt; read before use; no mode was broken. Only change:
pool of 4 processes instead of 8, with the number of seeds kept at 40, 8 for mode level1).
Logs: code_logs/code_random_{small,mid,huge,level1,affine}.log. Seeds 1000 to 1039.
In every mode each yes-answer's filling is checked for structure (exactly the level-k blanks,
Python ints in 0..n-1) and then by a program that is not bookworm/fast.py (named per mode).

| Mode | Bases | Levels | Truth from | Filling checked by | Instances | Yes = fillings | Wrong answers | Wrong fillings | Other |
|---|---|---|---|---|---|---|---|---|---|
| small | 2 to 7, 1 to 4 columns, at most 40,000 fillings | 1 to 5, 8,000 each | my_brute (definition) | integers (level 1), my_statement | 40,000 | 24,837 | 0 | 0 | bf_grouping (round 1) differs: 0; my_literal on 28,750 instances with at most 600 fillings: 0 differences; restoration.solve answer or filling wrong: 0; exactly_one_fast wrong: 0 |
| mid | 11 to 80, 1 to 5 columns | 1 to 4, 5,000 each | round-1 referee's digit-enumerating Tower | integers (level 1), that Tower | 20,000 | 10,483 | 0 | 0 | my exact count vs Tower at level 1: 0 differences |
| huge | 10^6, 10^18, random 60-bit, 2^1024 + (0..999), 2^2000 + (0..999); 1 to 12 columns, dense, 60 % with digits at the ends of the range | 1 to 5, 8,000 each | section5_impl.solve5 (round 2) | integers (level 1), section5_impl.statement5 | 40,000 | 13,530 | 0 | 0 | section5_impl's filling rejected by exactly_one_fast: 0; exactly_one_fast vs statement5: 0 differences; my exact count at level 1: 0 differences |
| level1 | 2 to 9, 10 to 80, 10^6, 10^18, 60-bit, 2^1024 + small, 2^2000 + small, 10^400 + small (beyond the float range) | 1 | my exact digit-free count (code_common.my_count, own formulas) | integer arithmetic (Horner, no carries) | 40,000 | 28,085 | 0 | 0 | section5_impl: 0 differences; uniqueness (count = 1) vs exactly_one_fast and vs solve_fast at level 2: 0 differences; my count vs enumeration on 1,725 small instances: 0 differences |
| affine | huge base as in mode huge, digits 0, 1, 2, n-3, n-2, n-1; same pattern at base 37, 41 or 43 | 2 to 4 | round-1 Tower at the small base | section5_impl.statement5 | 12,000 | 3,889 | 0 | 0 | |

Totals: **152,000 random instances, 80,824 yes-answers, 80,824 fillings from solve_fast all
accepted by a program other than bookworm/fast.py, 0 disagreements of any kind.** Targets met:
40,000 small-base instances against the definition (levels 1 to 5), 20,000 with bases 11 to 80
against a digit-enumerating program, 40,000 dense huge-base instances against section5_impl,
40,000 level-1 instances including bases beyond the float range.

Limits of this check, to be read with the totals:
- For bases above 80 and levels >= 2 the comparison is still between two programs that
  implement Section 5 (fast.py and section5_impl.py). The only anchor outside Section 5 there is
  mode affine, which assumes that the answer does not change when a huge base is replaced by
  37, 41 or 43 with the digits kept at the same distance from 0 and from n. I did not prove that
  assumption; 12,000 agreements support it and the program together.
- At level 1 the anchor for huge bases is independent of Section 5's lemmas (exact counts by
  closed formulas), so there the test is a real one.

Observation (statistics, see issue C4 below): the largest set R_i in mode huge was 37 at level 3,
**313 at level 4 and 944 at level 5** (8,000 instances per level, up to 12 columns).

Issues from check 3:
- C4 (wording, note Section 8, "where the largest were 36 at level 3, 153 at level 4 and 79 at
  level 5"): these are maxima of one sample (2,000, 2,000 and 500 instances) and say little
  about what happens; with 8,000 dense huge-base instances per level I get 37, 313 and 944. The
  sentence is true as a report of the runs of Section 9, but "79 at level 5" being smaller than
  "153 at level 4" is an artefact of the smaller sample. See check 4 for how |R_i| grows with
  the number of columns.

Addition to check 3: levels 6 and 7 (the note says levels above 5 were not run).
code_test_level67.py, code_logs/code_level67.log. Bases 2 to 5 against my_brute: 4,000 instances
per level (1,847 and 1,770 yes), solve_fast, restoration.solve, their fillings and
exactly_one_fast: 0 problems. Huge bases against section5_impl: 3,000 dense instances per level
(628 and 544 yes): 0 disagreements, 0 fillings rejected. Largest R_i: 1,853 at level 6.

## Check 4. Sizes of numbers, performance, memory  (DONE)

### 4a. The new paragraph "Size of the numbers" (Section 5.4)

By hand: the three statements are right. For x <= -2n every filling of the blanks of levels
<= j gives e <= -2n + 2(n-1) = -2; for x >= 2n it gives e >= 2n - (n-1) = n+1; so no filling
of any level reaches -1, 0, n-1, n and beta_j(x) is the same "nothing" value on both tails
(by induction on j: the empty function at level 1, then "cap(number of fillings) on the nothing
value of the level below"). With merged neighbours the first piece therefore ends at or after
-2n and the last begins at or before 2n, so finite end points lie in [-2n, 2n], and
lo_p - dmax >= -2n - 2(n-1) > -4n, hi_p - dmin + 1 <= 2n + (n-1) + 1 = 3n. Correct, with room.

On the program (code_sizes.py, code_logs/code_sizes.log): bookworm/fast.py is loaded as a copy
in memory (the file is not touched) and run with the base and all written digits as objects of
an int subclass that records the result of every +, -, * and unary minus they take part in, so
every number derived from the base or a digit is seen, in `lift` and everywhere else.
- Part 1: all 343 patterns of cells (written / blank of level 1..6), lifted through levels 1 to
  6, bases 2 to 10, 10^6, a 60-bit base, 2^1024+643, 2^2000+1: 26,754 to 50,904 end points per
  base, **none outside [-2n, 2n]; the extremes -2n and 2n are both attained** (so the bound of
  the note on end points is exact); numbers formed in `lift` lie in **[-2n-1, 2n+1]**.
- Part 2: 600 random instances per base (1 to 8 columns, k = 1 to 6) through solve_fast and
  exactly_one_fast, 2.1 to 4.3 million recorded operations per base: end points in [-2n, 2n];
  in `lift` [-2n-1, 2n+1]; everywhere else in the program [-n-1, 2n-2].
- 0 violations. The bound "between -4n and 4n" holds; in the program nothing exceeds 2n+1 in
  absolute value. (Not an error: the note's bound is simply not tight.)

### 4b. code_logs/code_perf.log (first attempt; solve_fast, 4,000 to 32,000 columns, best of 3)

| Instance family | us per column at 4,000 / 8,000 / 16,000 / 32,000 columns | time ratio per doubling |
|---|---|---|
| base 10^18, k=2, one level-2 blank per column | 18.1 / 18.5 / 20.2 / 21.3 | 2.05, 2.18, 2.11 |
| base 10^18, k=2, dense | 22.2 / 22.7 / 23.9 / 25.0 | 2.04, 2.10, 2.09 |
| base 10^18, k=2, same column repeated | 5.6 / 5.6 / 6.0 / 5.7 | 2.00, 2.15, 1.90 |
| base 10^18, k=3, one level-3 blank per column | 35.8 / 39.5 / 40.5 / 46.5 | 2.21, 2.05, 2.30 |
| base 10^18, k=3, dense | 60.9 / 60.7 / 64.5 / 72.3 | 1.99, 2.13, 2.24 |
| base 10^6, k=3, dense | 57.1 / 58.8 / 61.3 / 69.1 | 2.06, 2.08, 2.26 |
| base 2^2000+1, k=3, dense | 70.5 / 70.7 / 73.8 / 81.1 | 2.01, 2.09, 2.20 |
| base 10^18, k=1, dense | 20.4 / 21.2 / 22.8 / 27.5 | |

- Proportional to the number of columns up to a slow rise of the time per column (20 to 30 %
  over a factor 8). My measurement (code_perf3.py part b, code_logs/code_perf3_bc.log) shows the
  rise is Python's garbage collector, not the algorithm: k = 3, base 10^18, 4,000 to 64,000
  columns, us per column with the collector on: 37.5, 44.4, 50.6, 48.3, 54.4 ("one") and 58.7,
  60.9, 62.8, 69.1, 72.5 ("dense"); with the collector off: 32.6, 33.0, 33.3, 35.9, 33.7 and
  55.7, 55.5, 55.3, 55.3, 55.5.
- Dependence on the base: at k = 3 dense, 32,000 columns: 69.1 (10^6), 72.3 (10^18), 81.1
  (2^2000+1) us per column, with identical statistics (largest R_i 54, 17 pieces). A 100 times
  longer base costs 17 % more: integer arithmetic and hashing of digits only.
- All fillings in that log passed the structure check, and statement5 up to 8,000 columns.

### 4c. restoration.solve at level 1 after change (1)  (code_perf3.py part a, code_logs/code_perf3_a.log)

Base 2, every cell a level-1 blank, best of 3, filling checked by integer arithmetic each time:

| columns | OLD code (code_perf2.log) | NEW code | new us per column |
|---|---|---|---|
| 5,000 | 0.371 s | 0.093 s | 18.6 |
| 10,000 | 1.927 s | 0.183 s | 18.3 |
| 20,000 | 8.537 s | 0.376 s | 18.8 |
| 40,000 | 46.531 s | 0.742 s | 18.5 |
| 80,000 | 232.597 s | 1.488 s | 18.6 |

Time ratios per doubling: old 5.2, 4.4, 5.5, 5.0; new 1.97, 2.05, 1.97, 2.01. **The quadratic
behaviour is gone; the new branch is linear.** Also checked on 40,000 columns: an instance
without blanks, invalid -> (False, None); valid -> (True, {}). Base 10, dense level 1, 2,000 to
16,000 columns: 489 to 508 us per column (flat; the cost is the n^3 enumeration, done twice per
column, once for the example and once in Tower.step).

### 4d. Anything else that grows faster than linearly?

In the code itself: no. Every loop over columns does work bounded by (pieces) x |R_i| x (cost of
T_{k-1}); `nodes` gets at most |R_i| entries per column; `_rebuild` is one pass; Tower.memo and
profile_cache grow by a bounded amount per column.

But "bounded" hides |R_i|, and this is the one finding of this lens that matters for the text:

- **C5 (minor; note Section 8 lines 588-591 and Section 9, row "Growth of the Section 4
  algorithm", line 632).** On instances in which EVERY column has a level-k blank (variant
  "dense" of code_perf.py: one level-k blank per column, each other cell a blank of a random
  level 1..k with probability 1/2), the sets R_i are not small and, in the range one can run,
  keep growing with the number of columns, so the measured time is far from proportional to m
  at levels 4 and 5 (code_perf4.py; code_logs/code_perf4_k4.log, code_perf4_k5.log):

  | level | base | columns | largest R_i | time | us per column |
  |---|---|---|---|---|---|
  | 4 | 10^18 | 125 | 81 | 0.037 s | 295 |
  | 4 | 10^18 | 1,000 | 694 | 0.551 s | 551 |
  | 4 | 10^18 | 4,000 | 3,857 | 8.24 s | 2,060 |
  | 4 | 10^18 | 16,000 | 7,237 | 54.8 s | 3,423 |
  | 5 | 10^18 | 125 | 1,399 | 0.376 s | 3,009 |
  | 5 | 10^18 | 250 | 9,283 | 3.36 s | 13,452 |
  | 5 | 10^18 | 500 | 47,782 | 35.2 s | 70,494 |

  (Another level-4 instance with 16,000 columns reached |R_i| = 13,008 and a peak of 2.2 GB.)
  This is a property of the algorithm, not of fast.py: on the same instances section5_impl
  reports the same set sizes (81, 1,053, 230, 694), and at base 4, level 4, with 125 / 250 / 500
  columns fast.py, restoration.solve and the round-1 Tower all report 140 / 251 / 1,656, with
  restoration.solve taking 0.26 / 1.05 / 10.8 s (code_perf5.py, code_logs/code_perf5.log).
  At level 3 the same family is flat (largest R_i 54 from 4,000 to 32,000 columns).
  Theorem A is not touched (for fixed k, |R_i| <= |Q_{k-1}|), and Section 8 already says the
  constants are useless from k = 4 on. What is misleading is the evidence offered next to it:
  "the sets R_i had at most 35 elements, except ... 36 at level 3, 153 at level 4 and 79 at
  level 5" comes from instances with at most 12 columns, and "time proportional to the number
  of columns ... the set of states kept never exceeded 16" at level 4 comes from base 4 with at
  most 80 columns and blanks of the top level in few columns. Suggested fix: say in Sections 8
  and 9 that these figures are for the instance families of the scripts, and that with a
  top-level blank in every column the sets grow into the thousands at level 4 (tens of
  thousands at level 5) within a few hundred to a few thousand columns, so that from level 4 on
  the program is linear in m only in theory.
  With random levels and no forced top-level blank (code_perf3.py part d, base 10^18, 12 to 200
  columns, 40 instances each) the sets stay small: at most 36 / 55 / 152 at levels 3 / 4 / 5.

### 4e. Memory of the cache in bookworm/fast.py  (code_perf3.py part c; code_perf2.log)

| base | k | columns | cached columns | distinct blank patterns | profile cache | whole solve_fast (peak) |
|---|---|---|---|---|---|---|
| 10^18 | 3 | 16,000 | 11,916 | 38 | 56.4 MB | 94.2 MB |
| 2^2000+1 | 3 | 16,000 | 12,156 | 38 | 82.5 MB | 126.7 MB |
| 10^18 | 4 | 16,000 | 11,998 | 62 | 80.2 MB | 2,171.7 MB (R_i up to 13,008) |
| 2^2000+1 | 4 | 16,000 | 12,058 | 62 | 105.8 MB | 2,010.8 MB (R_i up to 6,740) |

The cache costs 5 to 9 KB per distinct column and is linear in the number of columns; it is
wasteful (issue C1: 38 or 62 entries would do) but not a problem for any claim of the note,
which states operation counts and no memory bound. The memory that does become a problem is
not the cache but the back-pointer list and the memo of T when R_i is large (issue C5).

Issues from check 4: C5 above; C1 confirmed by measurement.

## Check 5. The author's tests and the evidence files  (DONE)

Run on the current code (after change (1)); outputs in code_logs/code_rerun_*.txt.

| Script | Exit | Compared with | Result |
|---|---|---|---|
| bookworm/tests/smoke.py | 0, ALL PASS | evidence/bookworm/smoke.txt | identical |
| bookworm/tests/fast_unit.py | 0, ALL PASS | evidence/bookworm/fast_unit.txt | identical (208,680 and 160,000 cases; pieces 9, 13, 17, 21, 25, 27, 29, 29) |
| bookworm/experiments/exhaustive_small.py | 0 | evidence/bookworm/exhaustive_small.txt | identical except the last line's time (17 s instead of 20 s): 110,032 instances, 0 mismatches |

evidence/bookworm/fast_crosscheck.txt was replaced at 23:50 while I worked. I did not keep a copy
of the file it replaced; compared with the other referee's rerun of the earlier code
(text_rerun_fast_crosscheck.txt) **only timing values differ** (Part 2, 3, 5 and total times, and
the seconds of eight Part 4 lines). All counts are the same: Part 2 32,500 instances and 20,610
fillings, Part 3 4,900 and 2,461, Part 5 8,500, 0 problems; largest sets 36, 153, 79 as quoted
in Section 8.

- C6 (wording, note Section 9, row "Huge bases ... Part 4", line 630: "at most 0.07 s per
  instance"): the regenerated fast_crosscheck.txt has 0.082 s (base 10^30, level 3, 2,000
  columns) and 0.083 s (base 2^1100+1, level 3, 2,000 columns). The quoted bound is from the
  earlier run. Write "under 0.1 s" or quote the new maximum.
- Section 9, "about 0.9 s for 1,600 columns at level 2": scaling.txt has 0.914 s. Agrees.

## Summary

Verdict for this lens: **correct, with minor fixes to the text**. No error was found in
bookworm/fast.py or in restoration.solve, in either branch.

Numbers: 3,060,065 exhaustive instances (first run) of which 1,285,125 re-run after change (1)
with identical results; 152,000 random instances in five modes plus 14,000 at levels 6 and 7;
every filling returned for a yes-answer (1,282,453 + 1,282,453 exhaustive, 80,824 + 4,789 random
from solve_fast) accepted by a checker that is not bookworm/fast.py; 0 disagreements.

Issues, most important first:
- C5 minor: R_i, time and memory grow strongly with the number of columns at levels 4 and 5
  when every column has a top-level blank; Sections 8 and 9 quote figures that suggest otherwise.
- C6 wording: "at most 0.07 s" in Section 9 no longer matches the regenerated evidence (0.083 s).
- C4 wording: the maxima 36 / 153 / 79 of Section 8 are sample maxima (I get 37 / 313 / 944).
- C1 minor: the profile cache is keyed by the whole column; 38 to 62 entries would do.
- C2 minor: input validation only through `assert`; written digits >= base are not rejected.
- C3 wording: digits are chosen on the way, not "at the end" as Section 5.5 says.

Unresolved (could not be verified by me):
- For bases above 80 at levels >= 2 there is still no test against the definition or against
  a digit-enumerating program; the comparison is with section5_impl (same Section 5) and with
  the base-replacement test (mode affine), whose premise I did not prove.
- Levels above 7 were not run; levels 6 and 7 only on 14,000 instances.
- The first exhaustive run was not repeated in full after change (1) (25 of the 45 families,
  all with k >= 2, were not re-run; change (1) only touches the k == 1 branch).
- I compared the regenerated fast_crosscheck.txt with another referee's rerun, not with the
  file it replaced.
