# Referee report on `research/bookworm/bookworm_in_p.md` (draft v0.1, 24 Nov 2026)

Status of this report: FINAL (24 November 2026).

Referee: adversarial AI reviewer (Claude). Not a human expert. Nothing under `bookworm/` and
nothing in the note was edited (the project's scripts were run with `python3 -B`, so not even
bytecode was written). Everything written by this review is in
`research/bookworm/verification/`.

Paper: Chapman, Chung, Demaine, Irino, Hendrickson, Kamata, Uehara, FUN 2026, LIPIcs 366,
article 12 (`references/papers/FUN2026.12_bookworm_meta_restoration.pdf`; I read the text
extraction and rendered pages 4, 8, 9, 12, 13, 14 of the PDF to check the figures and
formulas against it).

## Verdict

**Correct with minor fixes**, as far as the mathematics goes. One major issue, which is not
mathematical: prior work by the paper's own authors (issue 1).

* Theorem A and Theorem B: I found no error. Every step of Section 4 was checked by hand, and
  Lemma 1, Lemma 2, Lemma 3 and the claim about the sets R_i were each tested numerically as
  stated (4.36 million individual statements, 0 violations). An implementation written by me
  from the paper and the note, before opening the project's code, agrees with the definition on
  2.81 million exhaustively enumerated instances and 139,000 random ones (0 mismatches), and with
  `bookworm/restoration.py` on 29,000 instances (0 disagreements).
* The claim that the level-2 algorithm printed in Section 6.2 of the paper is incorrect is
  right, and so is the remark about Lemma 13. I tried five readings of the printed text; none
  gives a correct algorithm.
* **Major, Section 5.** An earlier version of that algorithm exists: Yota Irino's 2025 JAIST
  master's thesis (in Japanese; found by the project's novelty check, verified by me). It has
  an extra pruning rule, and it answers the note's only counterexample correctly. It is still
  wrong, in both directions, but the note needs a different example to show that
  (`10A + 10_ = 2__`, A a level-2 blank, defeats every version). The same thesis already
  contains the uniqueness test by counting, so the note's Theorem B is not new and the remark
  on Lemma 13 must credit it.
* All numbers in the table of Section 7 match the files in `evidence/bookworm/`, and all four
  experiments reproduce exactly when rerun (timings aside).
* Twelve further minor or wording issues. The ones that matter most: the cost model (the result
  is polynomial in the base n, not in log n, and the title does not say so) and three
  inaccurate descriptions of the evidence (top cell, range of bases, one denominator).

## Issues

Severity scale: fatal / major / minor / wording. None is fatal.

| # | Severity | Location | Description | Suggested fix |
|---|---|---|---|---|
| 1 | major | Section 5 ("No longer version of the paper was found"; the example; the paragraph on Lemma 13); Theorem B; Section 6 "More addends" | Two earlier works by the paper's authors exist and are not cited by the note (nor by the FUN paper): (A) Irino, Kamata, Uehara, IPSJ SIG Technical Report 2024-AL-199 No. 6, 2024; (C) Y. Irino, master's thesis, JAIST, March 2025, http://hdl.handle.net/10119/19825. Verified by me: repository records fetched; thesis PDF downloaded (35 pages); thesis pages 17, 22, 23 read as page images. Consequences. (i) The thesis proves its Theorem 4.2 (level 2, claimed O(m log n)) with a different algorithm: columns without a level-2 blank are labelled with the number of fillings and pruned (both edges leaving a vertex are deleted if both are non-zero; labels of 2 or more are deleted); columns with a level-2 blank use the rule of FUN Section 6.2. On the note's example this version answers "no", which is correct. So the note's only counterexample refutes the FUN text but not the algorithm of the same authors that the FUN text abbreviates. (ii) The thesis version is nevertheless incorrect: my implementation of it gives 18 wrong "yes" and 795 wrong "no" on the 8,192 level-2 instances in base 2 with two columns; a more charitable variant gives 42 and 140. (iii) Thesis Theorem 3.4 (decision, construction and counting of solutions, with the counting recurrence on page 17) and report Corollary 2.5 already give the uniqueness test. The note's Theorem B is therefore not new, and its bound O(n^3 m) is weaker than theirs. The FUN paper's Lemma 13 is a gap in the printed proof, not a missing result. (iv) Thesis Theorem 3.9 covers k addends at level 1. (v) Thesis Section 5.3 poses the level-k question as future work, so it was open in March 2025 too. | Cite (A) and (C). Replace "No longer version of the paper was found". Add a counterexample that defeats all versions: base 10, `10A + 10_ = 2__` with A a level-2 blank (for every A there are exactly 10 solutions, so the answer is "no"; the FUN text, the thesis algorithm read literally and my charitable variant all answer "yes"; verified by program and by hand). Say that Theorem B restates a known result. Reword the Lemma 13 paragraph accordingly. Consider writing to the authors before circulating Section 5. |
| 2 | minor | Title; Section 2, third bullet ("Theorem 2 is nevertheless true: it is the case k = 2 of Theorem A"); Section 5 ("Both statements of the paper ... are true"); Section 2 second bullet ("no level of the hierarchy is climbed") | Theorem A gives time O(C_k n^3 m). That is polynomial in the input length only if the base n is polynomially bounded (or written in unary). The first bullet of Section 2 says so, but the title and these three sentences are unqualified. The FUN paper calls O(nm) polynomial, so the reading is fair for that paper. But the test in its Lemma 16 is a range check (constant time in arithmetic operations), and the authors' earlier thesis states all its bounds as O(m log n). So the authors' own standard is polynomial in log n, and the note does not reach it. | Add "for every fixed k" and "in time polynomial in the base and the number of columns" to the title or first paragraph; write "true in the paper's cost model" in the sentences about Theorem 2 and Lemma 13. Better: prove the log n version (item U1; my probe found at most 5 behaviour classes per column for bases 4 to 64). |
| 3 | minor | Section 1 ("Definitions are those of the paper"); Section 5 ("instances that fit the paper's model (top cell a written digit)"); Section 7 row 5 | The paper fixes the top cell: C_{m+1} = (0, 0, alpha) with alpha in {0, 1} a constant (Figure 5 prints a "1"). The note lets the top cell be a blank of any level or any written digit. This is a harmless generalisation (the paper's instances are a special case), but it is not announced, and "top cell a written digit" is not the paper's model: it must be "a written 0 or 1". | State the generalisation in Section 1. In Section 5 and Section 7 write "written 0 or 1". |
| 4 | minor | Section 7 row 5 and Section 5 ("277 of 16,204") | The denominator 16,204 contains 1,426 instances whose top cell is a written digit >= 2. They are outside the paper's model and are trivially "no" for both programs. Inside the model the count is 277 of 14,778 (1.87 %, not 1.71 %). I regenerated the instances to confirm; all 277 errors have top 0 or 1. The stated range "1.3 to 3.0 percent" still holds. | Replace by "277 of 14,778", or restrict `crosscheck.py` to top in {0, 1} for this statistic. |
| 5 | minor | Section 7 rows 3 and 4 ("bases 2 to 10") | `crosscheck.py` draws the base from [2, 2, 3, 3, 4, 5, 10]. Bases 6, 7, 8, 9 are never used (regenerated counts for 40,000 instances: base 2: 12,641, 3: 12,597, 4: 5,569, 5: 5,136, 10: 4,057). | Write "bases 2, 3, 4, 5 and 10", or draw the base uniformly. (My own runs use every base 2 to 10; 0 mismatches.) |
| 6 | wording | Section 7 row 5 ("every error is a wrong yes") | For the exhaustive set (106 of 8,192) the output file does not record the direction of the errors. The statement is true: my rerun gives 106 wrong "yes", 0 wrong "no", and it also follows from the necessity argument. | Print the direction in `exhaustive_small.py`, or cite the argument. |
| 7 | wording | Section 6 ("in all experiments the sets R_i had at most a few dozen elements (Section 7)") | The size of R_i is recorded only in the scaling runs (largest 16). In my runs the largest R_i was 36 at level 3 and 64 at level 4 (random instances), and 79 at level 4 on dense instances with 20 columns. Still small, but "all experiments" is not what the evidence shows. | "at most 16 in the scaling runs"; or record it in `crosscheck.py`. |
| 8 | minor (needs a sentence each) | Sections 1, 4 and 5 | (a) Section 1: "carries are determined by the digits" is used in Lemma 1 to avoid double counting but not justified (a_i + b_i + c_{i-1} <= 2n - 1, so c_i is the quotient). (b) Identity (1) is stated for two summands and applied to sums of many terms. The product half of (1) is never used in the proofs. (c) Lemma 2 writes run_{j-1}((U, W), i) with W defined only on columns 1..i; needs "run_j(U, i) depends only on the part of U in columns 1..i". (d) Running time: the cost of testing membership in Acc_{k-1} is not counted (it is bounded by a function of k alone). (e) Section 5: "necessary for a unique solution" is stated without the one-line proof. | Add the sentences. None of these is an error. |
| 9 | wording | Section 2 (witness remark) | "keep, for every reachable state, one filling that leads to it" describes k >= 2. For k = 1 there are no sets R_i; the code keeps one example filling per carry instead. | Add "(for k = 1: per carry)". |
| 10 | minor | Section 6, extensions | "More addends": with r addends the final carry can be as large as r - 1, so the sum may need more than one extra digit when r > n; the note does not say how many boundary columns there are. "Exactly t": besides the cap, Acc_1 must become "q_0 = t", Acc_j "capped sum = t", and the value set {0, ..., t+1}. Both extensions and "restricted cells" are otherwise justified; I tested all three (21,000 instances, 0 mismatches), so "not tested separately" can be updated. | One sentence each. |
| 11 | wording | Theorem A ("The same holds for subtractive restorations") | Depends on the definition of a subtractive restoration chosen in Section 4.4; the paper gives none. The caveat is in 4.4 but not in the theorem. | Put "(as defined in Section 4.4)" in the theorem. Supporting point worth citing: the paper itself uses the row swap G3 - G2 = G1 for cryptarithms in its Section 5.1. |
| 12 | wording | Section 5 | (a) Worth saying that the paper's per-edge Lemma 17 is correct (verified, see Section 3 below) and that the defect is only the path criterion. (b) The reading used (start at v_{0,0}, end at v_{m+1,0}) is the one most favourable to the paper; Section 6.1 literally says "from v_{0,0} and v_{0,1} to v_{m+1,0} or v_{m+1,1}", which is worse. | Add the two remarks. |
| 13 | wording | Section 7 row 3 ("a brute force and a dynamic programme written independently by a different AI agent"); row 2 | The other dynamic programme (`research/candidates/sweep_scripts/levelk_addition_sanity.py`) is separate code but the same algorithmic idea (nested counters capped at 2), so it is not an independent method; only its brute force is an independent check of the definition. I cannot verify who wrote it. Row 2: in the exhaustive runs the top cell ranges over written 0, written 1 and blanks only (so for base 3 the written 2 is excluded); harmless. | "independently coded"; mention the top-cell range. |

## 1. Fidelity to the paper

Read: Section 2.1 (Definitions 4 and 5), Section 4.1 with Figures 5 and 6, Section 6 in full.

| Point | Paper | Note | Match |
|---|---|---|---|
| Quantifiers | Definition 5: EX v_k : EX! v_{k-1} : ... : EX! v_1 : [v in P(s)], v_i = variables of type i | same formula | yes |
| Meaning of nested EX! | "exists and is unique", evaluated inside out; confirmed by the rewriting in the proof of Theorem 11 and by the counting in the proof of Lemma 8 | "exactly one x satisfies P", S_j(U) defined recursively | yes |
| Level 1 | "Is A nonempty?" | "can the puzzle be completed" | yes |
| Empty levels | t is any function X -> {1..k}, not required to be onto; Lemma 17 case (2) uses "uniqueness holds vacuously" | any cell may have any level; empty level = one empty filling | yes |
| Several levels in one column | allowed (Lemma 17 treats columns with type-1 and type-2 entries) | allowed | yes |
| Digits | assignment s in {0..n-1}^k, no rule on leading zeros | same | yes |
| Instance | two m-digit addends, sum of length m or m+1, boundary columns C_0 = (0,0,0) and C_{m+1} = (0,0,alpha), alpha in {0,1} | m columns, c_0 = 0 instead of C_0 (equivalent), boundary column (0,0,t) | see below |
| Carry rule | Carry(C_i) = 0 if c1 + c2 + Carry(C_{i-1}) < n, else 1 | a_i + b_i + c_{i-1} = s_i + n c_i, c_0 = 0, c_{m+1} = 0 | yes (equivalent; I also checked that validity by this rule equals validity by integer arithmetic on every small instance) |
| Base in the input size | base n is part of the instance; running times stated as O(n) and O(nm) and called polynomial | O(C_k n^3 m), with an explicit caveat | fair reading, see issue 2 |

Mismatch, stated precisely: in the paper alpha is a constant in {0, 1} (0 when the sum has m
digits, 1 when it has m+1). In the note the top cell t may also be a blank of any level, or a
written digit >= 2 (then the instance has no solution). The note's problem therefore contains
the paper's problem; nothing is lost, but it should be said (issue 3).

"Polynomial in n" is a fair reading of the paper's O(nm): the paper states Lemma 16 and Lemma 17
as "O(n) time" and the whole algorithm as O(nm). Under a strict binary encoding of the digits
neither O(nm) nor O(n^3 m) is polynomial in the input length m log n.

## 2. The proof (Section 4 of the note)

| Statement | Decision | Comment |
|---|---|---|
| Identity (1), sums | proved | used for many summands: trivial induction, not stated |
| Identity (1), products | proved | not used anywhere in the proofs |
| x = 1 iff cap(x) = 1 | proved | |
| Q_j, init_j, Acc_j | well defined | Q_1 has 9 elements and Q_2 has 19,683: correct |
| "allows", step_1, step_j, run_j | well defined | the extra condition c' = 0 in column m+1 is redundant for n >= 2 (0 + 0 + c = t + n c' forces c' = 0) but harmless |
| Lemma 1 | proved | relies on carries being determined by the digits (true, issue 8a); checked at every column index |
| Lemma 2 | proved; needs another sentence | notation with partial W (issue 8c) |
| Lemma 3 | proved | the sets {W : run = q} for different q are disjoint, so the cap of the sum over accepting states is the cap of the number of good W |
| Algorithm for the outermost quantifier and R_i = {run_{k-1}(V, i)} | proved | |
| Level 1 and Theorem B | proved | not new, see issue 1 |
| Running-time bound | true; needs another sentence | acceptance test not counted (issue 8d). C_2 = 2 * 9 * 2^2 = 72 correct. C_3 = 3 * 19,683 * 81 = 4,782,969 correct. The bound is loose but valid. |
| Subtraction | true for the stated definition | x - y = z with borrows is y + z = x with carries; same blanks, same valid fillings, hence the same truth value at every level (issue 11) |
| Witness claim (Section 2) | true; needs another sentence | follows from the induction for R_i with back-pointers (issue 9); 15,184 fillings returned by `solve` were checked by my own evaluator of the definition, all correct |

Points I was asked to look at specifically:

* Off-by-one in column indices: none. Lemmas 1 and 2 were tested for every i from 0 to m+1.
* Boundary column and a blank top cell: correct. In all my exhaustive families the top cell
  ranges over every written digit and blanks of every level.
* Is capping at 2 enough at every level, including the sum over accepting states: yes, by (1)
  for sums. Tested directly as Lemma 3 at every level j (809,271 statements).
* Independence of local fillings across columns: used correctly; the blanks are distinct cells
  with independent domains, so a filling of columns 1..i is exactly a pair (filling of columns
  1..i-1, local filling of column i).
* No statement of Section 4 is false.

## 3. The claim about the printed algorithm (Section 5 of the note)

**The reading is fair.** The edge rule is quoted verbatim. The paper then decides "by checking
whether this graph contains a valid path from the leftmost vertex (typically v_{0,0}) to the
rightmost vertex (typically v_{l,0})" and concludes "Reachability in this graph determines
whether a globally consistent and unique assignment exists". "Valid path" is not defined
anywhere; the closing sentence fixes the meaning as reachability.

**The example is inside the paper's model**: base 10, two 3-digit addends, a 3-digit sum
(alpha = 0), blanks of type 1 only; Definition 5 does not require a type-2 blank to exist.

**By hand.** Columns, least significant first: (_, _, 0), (0, 0, _), (1, 1, 2), boundary (0, 0, 0).
Units: x + y = 0 gives (0, 0) with carry 0; x + y = 10 gives the nine pairs (1,9) ... (9,1) with
carry 1. Tens: digit = carry, no carry out. Hundreds: 1 + 1 = 2. So 1 + 9 = 10 solutions and the
level-2 answer is "no". Printed algorithm: the units column has an edge 0 -> 0 (one filling) and
no edge 0 -> 1 (nine fillings); tens has 0 -> 0 and 1 -> 0; hundreds and the boundary column have
0 -> 0. The path v_{0,0}, v_{1,0}, v_{2,0}, v_{3,0}, v_{4,0} exists: answer "yes".

**By my own program** (`logs/lemma17_and_examples.txt`): 10 solutions by three independent
counts; definition "no"; my Section-4 implementation "no"; printed algorithm "yes".

**Alternative readings of the FUN text** (`run_printed_readings.py`, every level-2 instance
with top a written 0 or 1; base 2 with 1, 2, 3 columns and base 3 with 1, 2 columns):

| Reading | base 2, 2 columns (8,192) | base 3, 2 columns (31,250) | base 2, 3 columns (524,288) |
|---|---|---|---|
| R1 literal, path v_{0,0} to v_{m+1,0} (the note's) | 106 wrong yes, 0 wrong no | 306, 0 | 14,692, 0 |
| R2 start and end sets as printed in Section 6.1 | 1,438, 0 | 3,102, 0 | 82,572, 0 |
| R3 "the path is the only path in the graph" | 70 wrong yes, 800 wrong no | 252, 2,096 | 6,910, 97,554 |
| R4 R1 and exactly one path in the feasibility graph of Section 6.1 | 0 wrong yes, 930 wrong no | 0, 2,528 | 0, 109,684 |
| R5 edge = unique type-1 filling for the carry-in over both carry-outs | 0 wrong yes, 1,359 wrong no | 0, 2,232 | 0, 108,345 |

No reading of the FUN text that I could think of is correct. Smallest wrong "yes" of R1:
base 2, `01 + 0_ = __` (two solutions, each along a different carry sequence whose edges are
all unique). So the printed algorithm fails in two ways: other solutions along carry sequences
that use a non-unique edge (the note's example), and several all-unique carry sequences.

**The earlier version in Irino's thesis** (`check_thesis_algorithm.py`,
`logs/thesis_algorithm.txt`). This is the alternative reading a referee who knows the authors'
work would raise, so I implemented it from the Japanese text of the proof of Theorem 4.2
(thesis pages 22-23, read as page images). T1 is the text read literally. T2 is the most
charitable variant I could construct: the rule "both edges leaving a vertex are non-zero" is
applied only when both edges lead to vertices from which the addition can still be completed.
T2 is exact on instances without a level-2 blank (0 errors on all of them).

| Instance, base 10 (`_` level 1, `A` level 2) | Definition | FUN Section 6.2 as printed | Thesis, literal (T1) | Thesis, charitable (T2) |
|---|---|---|---|---|
| `10_ + 10_ = 2_0` (the note's example) | no | yes (wrong) | no | no |
| `10A + 10_ = 2__` | no | yes (wrong) | yes (wrong) | yes (wrong) |
| `10_ + 10_ = 200` | yes | yes | no (wrong) | yes |
| `1A0_ + 100_ = 2500` | yes | yes | no (wrong) | yes |
| `10_ + 10_ = [2]_0` (hundreds digit of the sum level 2) | no | yes (wrong) | no | no |

| Every level-2 instance, top a written 0/1 | FUN as printed | T1 | T2 |
|---|---|---|---|
| base 2, 2 columns (8,192) | 106 wrong yes, 0 wrong no | 18, 795 | 42, 140 |
| base 3, 2 columns (31,250) | 306, 0 | 54, 1,248 | 72, 300 |
| base 2, 3 columns (524,288) | 14,692, 0 | 2,574, 66,933 | 5,148, 20,752 |

Hand check of the second row: for every digit A the units column has 10 fillings (one for each
value of the blank below A; the sum digit and the carry are then forced), the tens digit of the
sum equals the carry, and 1 + 1 = 2. So there are exactly 10 solutions whatever A is, and the
answer is "no". All three algorithms see the path with A = 9 and carry 0, on which the units
column has the single filling 9 + 0 = 9.

Limits of this check: the algorithm is my reading of a Japanese proof; I did not check the
table of 12 column patterns that proves the thesis's Lemma 4.4; the thesis forbids leading
zeros and the FUN paper does not (the five hand examples have written non-zero leading digits
and are not affected; the exhaustive counts are in the FUN model). The thesis's informal
description also lets a level-2 blank be turned into a level-1 blank; its formal Definition
4.1 uses digits only, like the FUN paper. For `10A + 10_ = 2__` the answer is "no" either way
(with A turned into a level-1 blank there are 100 solutions). The table in Section 2.2 of
the project's `novelty_check.md` agrees with my T1 on the four examples it contains, and the
novelty check's own transcription of the algorithm, written separately from mine, gives the
same answers as my T1 on all 39,820 instances of four exhaustive families
(`logs/thesis_two_transcriptions.txt`). So two readings of the Japanese text coincide.

If these checks are right, no correct proof of the paper's Theorem 2 has been published, and
the case k = 2 of the note's Theorem A would be the first. That is a strong statement about
other people's work, resting on an AI reading of a Japanese thesis, and is the main reason to
contact the authors first.

The paper's Lemma 17 itself (the per-edge test) is correct: my case-by-case implementation
of its proof agrees with the edge rule evaluated by enumeration on all 7,956 (column,
carry-in, carry-out) triples for bases 2 to 7. The defect is the path criterion only.

"Never answers no wrongly" (for the FUN text) is true and provable in one line: if V makes the
puzzle uniquely solvable, with solution W and carry sequence l, then in each column the type-1
filling consistent with (l_{i-1}, l_i) is unique (a second one could be swapped in to give a
second solution), so every edge of l is present. Observed: 0 wrong "no" (and 15,442 wrong
"yes") on 593,464 in-model level-2 instances in my runs (575,826 exhaustive, 17,638 random).

**Lemma 13.** The remark is fair as a statement about the printed proof. Lemma 13 states
"admits a unique solution is in P"; the argument ends "we perform a reachability test ...
proving Lemma 13", which decides existence (Lemma 15 is an existence statement). Section 6.2
itself calls the level-1 algorithm one "which checks the consistency", while the introduction
promises an algorithm "to determine whether an arithmetical restoration puzzle has a unique
solution". On the note's example the Section 6.1 test answers "yes" although there are 10
solutions. But the correct argument (count the solutions with a recurrence over the two
carries) is in the authors' thesis, Theorem 3.4, so this is a gap in the printed text and not a
missing result (issue 1).

**Wording.** The note restricts its claim to the printed text, affirms both statements, and
allows for another version. That was careful, and the other version turned out to exist. My
own search (two English web searches, the DROPS page, the author page at erikdemaine.org)
found nothing; the project's novelty check (`research/bookworm/novelty_check.md`) found the
Japanese sources. I then verified them: the JAIST record (title, author, March 2025,
supervisor Uehara), my own download of the thesis PDF, and the IPSJ record (2024-AL-199, No. 6,
pp. 1-8); for the IPSJ report I read only the text extraction made by the novelty check
(Theorem 2.4, Corollary 2.5). Section 5 now needs the revision described in issue 1.

## 4. Independent reimplementation

`ref_impl.py` was written from the paper's definitions and Section 4 of the note before I
opened `bookworm/restoration.py`, `bookworm/experiments/` or `research/candidates/` (hashes and
time in `logs/sha256_before_reading_project_code.txt`). One change was made afterwards, for
speed only: the solution search prunes prefixes that cannot be completed. The exhaustive
comparison was rerun after the change (`logs/exhaustive_F_...`, 35,985 instances, 0 mismatches).

* (a1) `bf_literal`: every quantifier evaluated by enumerating all assignments with exact
  counts; validity by integer arithmetic (addend + addend = sum as numbers).
* (a2) `bf_grouping`: the set of all solutions by a carry-propagating search, then the
  quantifiers by projection and counting. Independent of (a1) in both parts.
* (b) `Tower`: Section 4 of the note, states built lazily, general in the number of addends,
  the cap and the allowed digits.
* (c) `printed_level2`, `printed_level1`: Sections 6.2 and 6.1 of the paper as printed.

Results (all logs in `logs/`):

| Test | Instances | Result |
|---|---|---|
| Exhaustive, (a1) = (a2) = (b), and uniqueness test = exact count: base 2 with 1 column (levels 1-6), 2 columns (1-5), 3 columns (1-2); base 3 with 1 column (1-5), 2 columns (1-3); bases 4 to 10 with 1 column (levels 1-2, up to 4 for base 4, 3 for base 5). Top cell over all digits and all blank levels. (a1) omitted on the three largest families. | 2,809,618 | 0 mismatches |
| Random, levels 1-4, bases 2-10 uniformly, 1-4 columns, five generators (random cells; random cells with digits from {0, 1, n-2, n-1}; erased correct additions; the same with every level used; the same with digits from {0, 1, n-2, n-1}) | 100,000 | 0 mismatches; 42,899 fillings returned by my own implementation checked by the definition, 0 wrong |
| Random, levels 1-4, 5-12 columns | 24,000 | 0 mismatches |
| Random, levels 5 and 6 | 12,000 | 0 mismatches |
| Long instances, 50-400 columns, at most 20,000 solutions, definition by (a2) | 3,000 | 0 mismatches (my implementation and the project's `solve`); the note says such sizes were "only timed, not verified" |
| Lemma 1, Lemma 2, Lemma 3, R_i, each as stated, at every column index | 40,000 instances; 4,362,254 statements | 0 violations |
| `bookworm.restoration` against mine: `brute_force`, `decide`, `solve` (witness checked by my evaluator), `printed_level2`, `has_unique_solution`, `count_solutions`, `parse` vs `make` | 26,000 (levels 1-6) plus the 3,000 long ones | 0 disagreements; 15,184 witnesses correct; `printed_level2` identical on 5,000 level-2 instances |

There is no disagreement to report. Code reading of `restoration.py` found nothing wrong; it
implements Section 4 as written.

## 5. Extensions and overclaims

* More addends, restricted cells, "exactly t": justified by the same proof. Two missing
  sentences (issue 10). Tested: r = 3 and r = 4 addends (with enough boundary columns),
  t = 2 and t = 3, random allowed-digit sets, and all three combined: 21,000 instances,
  levels 1-4, bases 2-6, 0 mismatches (`logs/extensions_*.txt`). At level 1, more addends is
  already Theorem 3.9 of the thesis (issue 1).
* "k as part of the input ... in PSPACE": correct (recursion depth is at most the number of
  non-empty levels, at most 3m + 1).
* "exactly half ... not covered": correct as a statement of scope.
* "A running time polynomial in log n" listed as open: correct that the note does not prove it.
* Title: accurate for each fixed k in the paper's cost model (time polynomial in n and m). It
  omits both qualifiers (issue 2). Read strictly, with input length m log n, the title is not
  established by the note: the algorithm is then pseudo-polynomial in the base. The tower in k
  is disclosed in Section 2 and Section 6 and is a constant for fixed k, so it does not affect
  the truth of the claim; the note is right that it says nothing when k is part of the input.
* Sections 2 and 6 contain nothing stronger than the proof supports, apart from the
  unqualified sentences of issue 2, the "all experiments" of issue 7, and the presentation of
  Theorem B without credit (issue 1).

## 6. Evidence audit

| Table entry (Section 7) | File | Match |
|---|---|---|
| 99,430 instances, 0 mismatches | `exhaustive_small.txt`: 81 + 256 + 625 + 192 + 500 + 1,080 + 2,187 + 16,384 + 78,125 | yes |
| 65,000 instances (31,435 yes); 31,435 fillings; 33,243 compared | `crosscheck.txt`: 11,826 + 9,708 + 8,094 + 1,807; 14,778 + 14,821 + 3,644 | yes |
| 65,000 (54,533 yes); 54,533 fillings; 31,875 compared | `crosscheck_planted.txt`: 20,000 + 16,742 + 14,438 + 3,353; 14,143 + 14,167 + 3,565 | yes |
| printed algorithm wrong on 106 of 8,192; 277 of 16,204; 431 of 14,143 | the three files | yes (but see issues 4 and 6) |
| 0.8 s for 1,600 columns; state set never above 16 | `scaling.txt`: 0.782 s; largest 16 | yes |
| "between 1.3 and 3.0 percent" (Section 5) | 1.29 %, 1.71 %, 3.05 % | yes |
| smoke tests pass | no output file; I ran `bookworm/tests/smoke.py`: ALL PASS, and checked its ten hand claims | yes |

Reruns: `exhaustive_small.py`, `crosscheck.py 20000 1`, `crosscheck.py 20000 7 planted`
reproduce the evidence files exactly apart from the time field; `scaling.py` reproduces every
field except the timings (0.97 s instead of 0.78 s for 1,600 columns, with other jobs running).
`scaling.txt` is two minutes older than the last change to `restoration.py`; the rerun shows it
is still current. My independent program reproduces the note's counts as well (for example
10,904 yes among the 16,384 level-2 instances in base 2 with two columns, and 106 wrong
answers of the printed algorithm).

Descriptions that do not match the scripts: issue 3 ("written digit"), issue 4 (denominator),
issue 5 ("bases 2 to 10"), issue 13 (top-cell range in the exhaustive run).

## Unresolved

Counted as unresolved because I could not fully verify them myself.

* U1. Whether the dependence on the base can be made polynomial in log n. Not claimed by the
  note. `probe_behaviour_classes.py` suggests it is routine: over all column patterns at
  levels 2 and 3 (four random choices of the written digits each), the local fillings of the
  top level fall into at most 5 behaviour classes for every base tried (4, 8, 16, 32, 64;
  up to 16 when all three cells are top-level). That is a probe, not a proof.
* U2. Whether the authors have a corrected level-2 algorithm that is not public. The two
  public versions (FUN text, thesis) are both incorrect by my checks; my reading of the thesis
  is a translation and its Lemma 4.4 table was not checked.
* U3. That the second program used in `crosscheck.py` was written by a different agent.
* U4. That the definition of subtractive restorations in Section 4.4 is the one the paper's
  authors intend; the FUN paper does not define it (thesis Theorem 3.5 treats subtraction by
  adapting the addition algorithm to borrows, which is consistent with it).
* U5. k as part of the input: open, and not claimed.
* U6. The IPSJ report was read only through a text extraction made by the novelty check.
* No human expert has read the proof. My check is a line-by-line reading plus the tests above.

## Checks performed

1. Read the paper's Sections 2.1, 4.1, 6 and 7 (text and rendered pages); compared every
   quotation in the note with the paper (open question 3, edge rule, "valid path"): all verbatim.
2. Line-by-line check of Section 4; arithmetic of C_2 and C_3 recomputed.
3. Exhaustive comparison: 2,809,618 instances, 0 mismatches.
4. Random comparison: 136,000 instances at levels 1-6 plus 3,000 long instances, 0 mismatches.
5. Lemma-level tests: 4,362,254 statements, 0 violations.
6. Extensions: 21,000 instances, 0 mismatches.
7. Printed algorithm: hand check and program check of the example; five readings on 564,108
   instances; Lemma 17 on 7,956 triples; counterexamples with a type-2 blank.
8. Thesis version of the level-2 algorithm: two variants on the same 564,108 instances and
   five hand examples; thesis pages 17, 22, 23 read as images; repository records fetched.
9. Project code against mine: 29,000 instances, 0 disagreements; code reading.
10. Evidence audit: all sums recomputed; four experiments and the smoke test rerun; generator
    of `crosscheck.py` replayed to classify the top cells and the bases.
11. Search for other versions of the paper (two web searches, DROPS page, author page).

## Files

* `ref_impl.py` - my implementation (definition, Section 4 algorithm, printed algorithms).
* `gen.py`, `run_exhaustive.py`, `run_random.py`, `run_lemmas.py`, `run_extensions.py`,
  `run_printed_readings.py`, `check_lemma17_and_examples.py`, `check_thesis_algorithm.py`,
  `run_compare_project.py`, `run_scale_check.py`, `audit_crosscheck_tops.py`,
  `probe_state_growth.py`, `probe_behaviour_classes.py` - tests; each has a usage line in the
  docstring at the top.
* `logs/` - every output quoted above, including `rerun_*.txt` (the project's own experiments
  rerun by me).
* `thesis_level2_transcription_by_novelty_agent.py` is not mine; it was placed here by the
  novelty check. I imported its `thesis_level2` function only for the comparison of the two
  transcriptions.

Sources opened on the web: https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FUN.2026.12 ;
https://erikdemaine.org/papers/Bookworm_FUN2026/ ; https://jaist.repo.nii.ac.jp/records/2009297
(thesis record and `paper.pdf`) ; https://ipsj.ixsq.nii.ac.jp/records/238533
