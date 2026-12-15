# Round 2 referee report, lens: earlier work and the published algorithms

Reviews `research/bookworm/bookworm_in_p.md` (draft v0.2): Sections 2 ("What is new and what
is not"), 6, 7 and the References. 24 November 2026. STATUS: COMPLETE.

Reviewer: AI (Claude), adversarial brief. Not a human check. My reading of the Japanese
sources is an AI reading; see "Unresolved".

## Verdict

**Correct with fixes.** The central claims of Section 6 hold: both published level-2
algorithms give wrong answers on explicit small instances, the quotations are verbatim, and all
five hand examples are right. Nothing I found affects Theorems A or A0.

Two findings need a change of text before the note is shown to anyone (both are a few
sentences):

1. **The last sentence of the regular-languages paragraph (Section 7) and the fourth "what is
   new" bullet (Section 2) are wrong as stated.** The classical theorem does cover a base
   that is part of the input, once columns are written bit by bit. Issue 1.
2. **The second example of Section 6.2 (`10_ + 10_ = 200`) is not robust.** It has no level-2
   blank, and the charitable reading already recorded by the round-1 referee answers it
   correctly. The claim "wrong in both directions" is still true; a robust example is
   `1A_ + 10_ = 250`. Issue 2.

The rest are minor or wording.

## What I checked, and how

| # | Check | Result |
|---|---|---|
| 1 | FUN paper Sections 1, 2.1, 4.1, 6.1, 6.2, 7 and references read in full from the extracted text | see issues |
| 2 | The three quotations of Section 6.1 and the quotation of Open Question 3, character by character | verbatim (substring; one initial capital lowered) |
| 3 | The five hand examples of Sections 6.1 and 6.2, by hand and with three programs: the project's, my own brute force, my own transcriptions | all as the note says |
| 4 | Necessity argument for the printed FUN condition, by proof and on 564,108 exhaustively enumerated instances | correct; 0 wrong "no" |
| 5 | The paper's Lemma 17, coded from the cases of its proof with interval arithmetic, against enumeration: bases 2 to 7, every column pattern and carry pair | 7,956 tests, 0 mismatches |
| 6 | Thesis Chapter 4 (printed pages 21 to 28 = PDF pages 25 to 32): PDF pages 25, 26, 27, 28, 29, 31 read as page images, 30 and 32 from the extracted text; Chapter 3 (Theorems 3.4, 3.5, 3.9, Lemma 3.7, Section 3.1.4) and Section 5.3 from text, PDF pages 1 and 21 as images | see issues |
| 7 | My own transcription of the thesis algorithm against the project's `thesis_level2` | identical answers on all 564,108 instances |
| 8 | The thesis algorithm in the **thesis's own model** (leading zeros forbidden, only instances legal there), three readings (literal and two charitable) | wrong in both directions under every reading, also on instances with a level-2 blank |
| 9 | IPSJ report: Theorem 2.4, Corollary 2.5, Theorem 2.6, Corollary 2.7, Lemma 2.9, Section 2.1.4, from the extracted text | see issue 5 |
| 10 | Regular-languages paragraph: mathematics checked; the claim about an input base tested with a program | see issue 1 |
| 11 | Every reference: against `novelty_check.md`, against the local copies, and four records re-retrieved from Crossref | fields agree; see issue 8 |
| 12 | Section 6.3 numbers against `evidence/bookworm/*.txt` | agree |

Files (all in this folder):

* `priorwork_checks.py`, output `priorwork_checks_output.txt` (249 s)
* `priorwork_bitserial.py`, outputs `priorwork_bitserial_output.txt` (47 s) and
  `priorwork_bitserial_output_run1_partial.txt` (an earlier, larger run that stopped at a bug
  in my level-3 code after levels 1 and 2 had finished)

## Task 1. Section 6.1 (the FUN paper)

**Quotations.** All three are verbatim substrings of Section 6.2 of the paper:

* "an edge v_{i-1,b} -> v_{i,b'} if there exists an assignment to the type-2 entries of column
  C_i such that there exists a unique way to fill in the type-1 entries of column C_i". The
  paper's sentence begins "We add an edge" and continues "such that:" with three conditions,
  which the note paraphrases fairly as "consistent with carry-in b and carry-out b'".
* "by checking whether this graph contains a valid path". Paper: "We can then decide
  solvability by checking whether this graph contains a valid path from the leftmost vertex
  (typically v_{0,0}) to the rightmost vertex (typically v_{l,0}, where l is the number of
  columns)."
* "reachability in this graph determines whether a globally consistent and unique assignment
  exists". Paper: the same with a capital R.

The quotation of Open Question 3 at the top of the note is also verbatim.

**Description of the algorithm.** Fair. One caveat: the paper never defines "valid path". The
note takes it to mean any path from carry 0 to carry 0. That is the natural reading, and
round 1 tried five readings, none correct. Section 6.1 should say that it is a reading
(issue 14).

**Examples.** By hand and by program (`priorwork_checks.py`, Part A):

| Instance | Solutions | Definition | FUN as printed |
|---|---|---|---|
| base 10, `10_ + 10_ = 2_0` | 10 (0+0; nine pairs with sum 10) | no | yes |
| base 10, `10A + 10_ = 2__` | 10 for every A | no | yes (A = 9, carries 0: 9 + 0 = 9 is the only filling) |
| base 2, `01 + 0_ = __` | 2 (01+00=01, 01+01=10) | no | yes |

All three as the note says. The third has written leading zeros. The paper has no rule
against them, so it is inside the paper's model. A variant without leading zeros that fails
the same way: base 2, `11 + 1_ = 1__` (11+10=101 and 11+11=110; every edge unique).

**Necessity.** The one-line argument is correct. If digits z for the level-2 blanks leave a
unique solution y with carries c, and some column i had a second level-1 filling consistent
with (c_{i-1}, c_i) given z_i, swapping it in changes no carry and gives a second solution.
So every edge of c is present, c_0 = 0 and the last carry is 0. Observed: 0 wrong "no" on
564,108 instances.

**Lemma 17.** Supported. The statement is about one column and its proof's case analysis is
right (I re-derived equation (1) and each case). My implementation of the cases agrees with
enumeration on 7,956 tests, the same count as round 1. Suggest "checked for bases 2 to 7".

## Task 2. Section 6.2 (the thesis)

**The thesis text (proof of Theorem 4.2, printed page 23), my translation of the decisive
sentences.**

* "When Color(C_i) = W, label as in the proof of Theorem 3.4 using Lemma 3.7." (the number of
  fillings for each carry pair)
* "When Color(C_i) = B, using Lemma 4.4, with the carries fixed to (alpha, beta), if
  assigning digits to the black cells makes the assignment to the white cells uniquely
  determined, put label 1 on the corresponding edge."
* W column: "When the labels of the two edges leaving v_{i,j} are not 0, assignments to the
  white cells exist for which the carries are (0, j) and (1, j), so these edges are not on a
  path corresponding to a unique solution. Also, when the label of an edge leaving v_{i,j} is
  2 or more, there are two or more ways to assign the white cells, so this edge is not on such
  a path either. Hence the label of an edge satisfying at least one of the two is rewritten
  to 0."
* B column: "Any edge with label 1 leaving v_{i,j} is on a path corresponding to a unique
  solution. This is clear because Lemma 4.4 guarantees that under these carries the
  assignment to the white cells of C_i is uniquely determined."
* "Suppose a path from v_{0,0} to v_{m+2,0} exists along which the product of the labels
  is 1. Assigning digits to the black cells along this path determines the white cells
  uniquely. Hence, by Lemma 3.6, Z+ has a unique solution."

**Is the note's description accurate?** Yes on all five points: labels of white columns, the
two pruning rules, labels of black columns, the acceptance condition, the leading-zero rule.

**Is `thesis_level2` a faithful transcription?** Yes for the literal reading. My own
transcription, written from the Japanese text without looking at it, gives the same answer on
all 564,108 instances (base 2 with 1, 2, 3 columns; base 3 with 1, 2 columns). Three
differences from the thesis as printed, none of which changes the two examples:

* the leading-zero rule is left out (the code and the note say so);
* black columns are labelled from the *statement* of Lemma 4.4, by enumeration, and not from
  the thesis's tables. The tables are not fully right: pattern 6, carry-out 1, carry-in 0
  lists no condition and gives x_2 = n - a_1, which is not a digit when a_1 = 0 (seen on the
  page image of printed page 27); the i = m tables use digits 2 and 3, which do not exist in
  bases 2 and 3. So the transcription is more favourable to the thesis than its own tables.
* the thesis prunes "in the order i = m+1, ..., 0"; the rule only looks at one column, so the
  order makes no difference in the literal reading.

**The two examples by hand, with the thesis's own tables.**

* `10A + 10_ = 2__`. Units column (A, _, _) is pattern 2. Its table, row carry (0, 0), has no
  condition and the example y_1 = n-1, x_2 = 0, x_3 = n-1, which is the note's "A = 9". Label
  1. Tens column (0, 0, _) is white with one edge from each vertex, both label 1, nothing is
  pruned. Hundreds 1 + 1 = 2. A path with product 1 exists: "yes". The definition says no (10
  solutions for every A). Wrong "yes", confirmed.
* `10_ + 10_ = 200`. Units column (_, _, 0) is white. From carry 0: label 1 to carry 0
  (0 + 0), label 9 to carry 1. Both non-zero, so both become 0. No path: "no". The definition
  says yes (100 + 100 = 200 only, because the tens column 0 + 0 = 0 refuses a carry). Wrong
  "no" under the literal reading, confirmed.

**A more charitable reading?**

* For the first example, no. The text says explicitly that every label-1 edge of a black
  column is kept. Any reading that keeps that sentence answers "yes".
* For the second example, yes. If rule (a) is applied only when both edges lead somewhere from
  which the addition can still be completed (round 1's reading T2), the answer is "yes",
  which is correct. So the note's second example depends on the literal reading. The note
  half-says so ("although one of them leads nowhere") but does not say that a repaired reading
  exists or that round 1 tested it.
* The claim "wrong in both directions" survives every reading I tried (T1 literal, T2 as
  above, T3 with "leads to an all-1 path in the already pruned part"). A wrong "no" that is
  robust, has a level-2 blank and written non-zero leading digits:

  **base 10, `1A_ + 10_ = 250`.** Solutions per A = 0..9: 0, 0, 0, 0, 9, 1, 0, 0, 0, 0. With
  A = 5 the only solution is 150 + 100 = 250, so the answer is yes. Thesis: the tens column
  (A, 0, 5) is pattern 11 and accepts carry-in 0 (A = 5) and carry-in 1 (A = 4), both label
  1. The units column (_, _, 0) has label 1 to carry 0 and label 9 to carry 1; both lead on,
  so rule (a) removes both under T1, T2 and T3. Answer "no".

**The thesis's own model.**

* Leading zeros: all three leading digits of both examples are written and non-zero, so the
  rule changes nothing. Computed in the thesis model: same verdicts.
* Which cells may be blanks: the (m+1)-th digit of the sum is a written 1 or absent. Both
  examples have a 3-digit sum. No effect.
* The informal description (Section 4.1 and Figure 16) lets a black cell be turned into a
  white cell instead of a digit. Definition 4.1 uses digits only. This never changes an
  answer: if turning some black cells white leaves a unique solution, giving those cells the
  digits of that solution leaves the same single solution. Confirmed by program (identical
  counts in every family).
* Exhaustive counts in the thesis's own model, literal reading, legal instances only:

  | Family | Legal instances | Wrong "yes" | Wrong "no" |
  |---|---|---|---|
  | base 2, 2 columns | 4,032 | 27 | 99 |
  | base 3, 2 columns | 18,000 | 39 | 516 |
  | base 2, 3 columns | 258,048 | 2,484 | 12,393 |

  Under T2: 27 and 36; 45 and 138; 2,700 and 5,994. Smallest cases in the thesis model with a
  level-2 blank: base 2, `1_ + 1_ = 1_A` (wrong "yes"), `11 + 1_ = 1A_` (wrong "no").

**One more point for fairness.** The thesis proof argues only one direction: a path with
product 1 implies a unique solution. `10A + 10_ = 2__` refutes that direction. The converse is
never argued in the thesis. The note could say so; it makes the criticism more exact.

## Task 3. Sections 2 and 7 against the sources

| Statement in the note | Source | Finding |
|---|---|---|
| Thesis Theorems 3.4, 3.5: decision, construction, counting in O(m log n) | Thesis p. 13: "解を持つかどうかを O(m log n) 時間で判定 ... 解の構成および解の個数の数え上げも O(m log n) 時間" | accurate. 3.5 is subtraction |
| Thesis Theorem 3.9, several addends | Thesis p. 17: O(k^3 m log n) for k addends | the note's "O(m log n) ... also with several addends" drops the k^3 (issue 5) |
| Counting recurrence | Thesis Section 3.1.4: dp[i+1][j] = sum of label times dp[i][.] | present in the thesis |
| 2024 report has the level-1 counting result in O(m log n) | Report Theorem 2.4: "線形時間アルゴリズムが存在する"; Corollary 2.5: "解の個数を線形時間で数え上げることができる"; Lemma 2.9 "定数時間" | the report says linear time with constant-time column tests, not O(m log n); counting is stated as a corollary with no argument; no several addends (issue 5) |
| "Level 2 in O(m log n) time is claimed in the thesis" | Thesis Theorem 4.2: "2重虫食い算には O(m log n) アルゴリズムが存在する" | accurate (in the thesis's model, with the leading-zero rule) |
| "and, as O(nm), in the paper" | Theorem 2: "solvable in polynomial time". Lemma 17: O(n) per edge. "we can construct the graph in polynomial time". O(nm) is stated only for the level-1 algorithm of Section 6.1 | not what the paper says (issue 4) |
| Thesis Section 5.3 asks about triple, quadruple, ... | "この2重虫食い算を，さらに3重，4重と拡張していったときに，それぞれの問題の計算複雑性が階層構造をもつのかどうかというのは興味深い問題である" | accurate. In context it follows the sentence on the additive double restoration, so the thesis asks what became Open Question 3 |
| FUN Lemma 13 and its printed proof | Lemma 13: "admits a unique solution is in P". Proof ends "we perform a reachability test from v_{0,0} and v_{0,1} to v_{m+1,0} or v_{m+1,1} ... proving Lemma 13" | accurate: the printed argument is an existence test. The quotation marks around "has a unique solution" are not the lemma's words (issue 9) |
| FUN Theorem 2 | "The level-2 meta-restoration problem with addition or subtraction is solvable in polynomial time." | accurate |
| Regular languages, fixed base | my own check | mathematically right |
| "does not cover a base that is part of the input" | my own check | **wrong as stated** (issue 1) |
| Droste and Gastin, Lemma 6.1 | text saved by the literature check: "Lemma 6.1 ([6, 7]). Let K be a locally finite semiring. Then any recognizable series S : A* -> K is a recognizable step function." | supported, but read in an author preprint, and credited there to earlier work (issue 8) |
| Marx 2008 showed level-2 SAT complete | Schaefer-Umans compendium, entry L21, "Reference: Marx [52]", where [52] is "D. Marx. Complexity of unique list colorability, 2005. manuscript." | supported only second-hand (issue 7) |
| Fewest clues problem | abstract of the FUN 2016 version (DataCite record saved by the literature check) | supported |

## Task 4. References

| Entry | Compared with | Finding |
|---|---|---|
| Chapman et al., FUN 2026, LIPIcs vol. 366, 12:1-12:15, DOI | PDF first page and PDF metadata ("LIPIcs, Vol.366, FUN 2026"), DataCite record | all fields agree, author order as printed |
| Irino, thesis, title, JAIST, March 2025, handle 10119/19825 | title page image (令和7年3月), repository page saved by the literature check | all fields agree |
| Irino, Kamata, Uehara, IPSJ 2024-AL-199, no. 6, pp. 1-8, 2024 | PDF header "Vol.2024-AL-199 No.6, 2024/9/6", 8 pages | agree. The record URL was not re-retrieved by me |
| Droste, Gastin, TCS 380(1-2):69-86, 2007 | Crossref, re-retrieved | agree |
| Büchi, MLQ 6(1-6):66-92, 1960 | Crossref, re-retrieved | agree |
| Marx, TCS 401(1-3):62-76, 2008 | Crossref, re-retrieved | agree |
| Demaine et al., TCS 748:28-39, 2018 | Crossref, re-retrieved | agree |

No field differs. What is missing or unclear is in issue 8.

## Issues

Severity: fatal / major / minor / wording.

**1. Major. Section 7, last sentence of "Regular languages"; Section 2, fourth bullet.**
Quoted: "it does not cover a base that is part of the input, where the alphabet grows with
n" and "what it adds in general is that the base may be part of the input".

The alphabet grows with n only if a column is one letter. Write each column as a block of
L = bitlength(n) letters, low bit first, the t-th letter holding bit t of n and, for each of
the three cells, bit t of the written digit or the mark "blank of level j". The alphabet has
at most 8 (2 + k)^3 letters and does not depend on n. On this word:

* "the digit of a blank is below n" is a comparison, low bit first: two states per cell;
* "a + b + c = s + n c'" is checked bit by bit with a bit-level carry d: at bit t,
  a_t + b_t - s_t - c' n_t + d must be even and d becomes half of it; d stays in {-2..2} and
  must be 0 at the end of the block. Memory: c, c', d.

So "the filling is valid" is a regular property of the word annotated with the bits of the
blanks, with a state count independent of n. A filling of the level-j blanks is a set of
positions per row (its 1-bits). "Exactly one" over tuples of sets is definable in monadic
second-order logic. Hence, for every fixed k, the yes-instances with the base in the input
form a regular language over a fixed alphabet, and the level-k problem is decidable in time
linear in m log n. This is Theorem A's qualitative statement, obtained from the classical
theorem (with a constant that is a tower in k, as is the note's C_k).

Evidence: `priorwork_bitserial.py` builds the note's own tower of capped counters on top of
this bit-level automaton. One transition table, whose keys contain no base, is used for all
bases. Results: levels 1 to 3 against the definition, bases 2 to 5, 4,500 instances, 0
mismatches; levels 1 and 2 against the project's Section 4 algorithm, bases 6 to 40, 3,000
instances, and level 3, bases 6 to 12, 300 instances, 0 mismatches; an earlier run, levels 1 and 2 against the definition, bases 2 to 9,
5,000 instances, 0 mismatches.

This is my own argument, not taken from a source, and no human has checked it.

Suggested wording, Section 7: "With one letter per column this needs a fixed base. Writing
each column bit by bit, with the bits of n repeated in every column, makes the alphabet
independent of n, and the same theorem then gives a linear-time algorithm for every fixed k
also when the base is part of the input. So membership in P follows from the classical
theorem in full generality. What this note adds is an explicit algorithm with explicit
bounds." Section 2, fourth bullet: replace by "For every fixed k, membership in P, also with
the base in the input, follows from a classical theorem on finite automata (Section 7). What
the note adds is an explicit algorithm, explicit bounds, and the two observations of
Section 6."

**2. Major (fairness). Section 6.2, second bullet.** Quoted: "`10_ + 10_ = 200` has the unique
solution 100 + 100 = 200, and the thesis algorithm answers 'no'".

True for the literal reading only. The instance has no level-2 blank, and the charitable
reading T2 of the round-1 report answers it correctly. `novelty_check.md` warned about
exactly this weakness for the paper's example. Replace it by, or add, `1A_ + 10_ = 250`
(base 10), which gives a wrong "no" under T1, T2 and T3, in the paper's model and in the
thesis's model. Say that the first example is independent of the reading and the second kind
is not.

**3. Minor. Section 6.3.** Quoted: "The thesis algorithm errs in both directions: 18 wrong
'yes' and 795 wrong 'no'; 46 and 493; 89 and 510 on the same three sets."

These counts are for the project's transcription, run in the paper's model without the
thesis's leading-zero rule, on sets that contain many instances that are not legal in the
thesis (written leading zeros, blank leading cells that may be 0). Say so, and give the
counts in the thesis's own model (table in Task 2: 27 and 99 of 4,032, and so on).

**4. Minor. Section 2, third bullet; Section 1, last paragraph.** Quoted: "and, as O(nm), in
the paper" and "The paper states its running times as O(nm)".

The paper states O(nm) once, for the level-1 algorithm of its Section 6.1. For level 2 it
states "polynomial time" (Theorem 2 and Section 6.2) and O(n) per edge (Lemma 17). Suggested:
"claimed in the thesis as O(m log n) and in the paper as polynomial time (O(n) per edge)".
Also "the claim is true" rests on Theorem A, which no human has checked: "we believe the claim
is true".

**5. Minor. Section 2, second bullet; Section 1; Section 7, first bullet; Section 6.3.**

* "This is in the authors' 2024 technical report and in Irino's 2025 thesis" and "the
  authors' earlier texts (Section 7) state O(m log n)": the report states linear time with
  constant-time column tests (Theorem 2.4, Corollary 2.5, Lemma 2.9). Only the thesis states
  O(m log n).
* "an additive restoration, also with several addends, can be decided and its solutions
  counted in O(m log n) time": several addends are in the thesis only, with O(k^3 m log n)
  (Theorem 3.9). Theorem 3.5 is the subtractive case.
* "The counting argument that is needed is in the authors' own earlier texts": the recurrence
  is in the thesis (Section 3.1.4). The report only states the corollary.

Suggested, Section 7: "Irino, Kamata and Uehara (2024), Theorem 2.4 and Corollary 2.5:
decision, construction and counting in linear time for two addends. Irino's thesis (2025),
Theorems 3.4 and 3.5: the same in O(m log n) for addition and subtraction, with the counting
recurrence written out (Section 3.1.4); Theorem 3.9: O(k^3 m log n) for k addends."

**6. Minor. Section 2, second bullet.** Quoted: "level 1, including counting the solutions
and hence testing uniqueness, takes O(m log n) time".

The number of solutions can be about n^(2m) (every cell blank), so it has about 2m log n
bits. Counting exactly in O(m log n) time is a unit-cost statement. The uniqueness test needs
only counts capped at 2, and for it the bound holds as stated. Add "as stated there".

**7. Minor. Section 7, third bullet.** Quoted: "The paper's 'level-2 SAT' (EXISTS EXISTS!
3SAT) was shown complete for the second level of the polynomial hierarchy by Marx (2008,
unique list colourability)".

* Marx's paper was not opened by anyone in this project. The attribution comes from the
  Schaefer-Umans compendium (entry L21), which cites a 2005 manuscript of the same title and
  says of itself "we have not verified all of the quoted results".
* The paper's level-2 SAT is for arbitrary formulae (its Theorem 11). The compendium entry is
  for 3-CNF. Hardness for 3-CNF implies the paper's k = 2 case; they are not the same problem.

Suggested: "The case k = 2 of the paper's Theorem 11 follows from the completeness of
EXISTS EXISTS! 3SAT, which the Schaefer-Umans compendium (entry L21) attributes to Marx
(published 2008)." Add the compendium to the references.

**8. Minor. References and the last paragraph of Section 7.**

* Elgot and Trakhtenbrot are named in Section 7 and are not in the reference list. Either add
  them or write "Büchi's theorem". If Elgot is added: the Crossref record in
  `novelty_check.md` has pages 21-51, Droste and Gastin's own reference list has 21-52.
  Verify.
* "Droste and Gastin 2007, Lemma 6.1": the lemma was read in an author preprint. The number in
  the journal version was not checked. The preprint credits the lemma to earlier work of the
  same authors ("[6, 7]").
* The fewest clues entry is the 2018 journal version; the abstract that was read is that of
  the FUN 2016 version.
* The report by Irino, Kamata and Uehara is listed under "not opened by Claude unless stated
  there", yet its PDF is in `references/papers/` and the literature check read it. Move it to
  "Read for this note".
* "only the items marked 'read' were opened by it": no item in the note's list carries such a
  mark. Either mark the items or drop the sentence.

**9. Wording. Section 6.3.** Quoted: "The paper's Lemma 13 says that 'has a unique solution'
is in P". Lemma 13 says "admits a unique solution is in P". "has a unique solution" is from
the paper's introduction. Use the lemma's words or drop the quotation marks.

**10. Wording. Sections 2, 6.2, 6.3, 7.** "the authors' 2024 technical report", "the same
authors", "the authors' own earlier texts": the report has three of the paper's seven authors
and the thesis one. Write "three of the authors" and "one of the authors". "The earlier
version" (title of 6.2): the paper does not cite the thesis; that the thesis is an earlier
version of Section 6.2 is an inference from the shared author, lemma structure and notation.
Write "An earlier algorithm by one of the authors".

**11. Minor. Section 6.3.** Quoted: "level 2 in polynomial time, even O(m log n) as the
thesis states (Theorem A with k = 2)".

The thesis states this for its own model, with the leading-zero rule. By the note's own
Section 8, restricted cells are covered by the algorithm of Section 4 and it is open whether
Section 5 extends to them. So Theorem A as written gives O(m log n) in the paper's model, not
yet in the thesis's. Either say "in the paper's model" or handle the single leading column
separately and say how.

**12. Minor. Section 9, first row of the table.** Quoted: "Hand-checkable puzzles (levels 1 to
3, the examples of Section 6) | `bookworm/tests/smoke.py` | pass". `smoke.py` contains one of
the five examples of Section 6 (`10_ + 10_ = 2_0`) and never calls `thesis_level2`. I checked
the other four (Part A of my script); they should be added to `smoke.py` or the row changed.

**13. Wording. Section 6.2, first paragraph.** Quoted: "labels the edges of columns with a
level-2 blank as the paper does". Add that the comparison uses the statement of the thesis's
Lemma 4.4 and not its tables, which is the reading more favourable to the thesis (see Task 2).

**14. Wording. Section 6.1.** Add "read literally; the paper does not define 'valid path'",
and point to the five readings tried in round 1. In Section 6.2 add that the thesis proof
argues only "path implies unique solution", which the first example refutes.

**15. Wording. Section 6.2.** Add one sentence on the informal description of the thesis (a
black cell may become a white cell): it changes no answer, for the reason given in Task 2.

**16. Wording. Section 6.1, third example.** `01 + 0_ = __` has written leading zeros. They
are allowed in the paper's model, but a reader may object. `11 + 1_ = 1__` in base 2 shows the
same failure without them.

**17. Wording. Section 2, first bullet.** Quoted: "the level-2 algorithms printed so far are
not correct". Limit it to what was checked: "the two level-2 algorithms found in print (FUN
2026, Section 6.2; Irino's thesis, proof of Theorem 4.2), read literally, give wrong answers
on explicit small instances". The March 2025 talk listed in `novelty_check.md` is known by
title only.

## Task 5. Fairness and tone, sentence by sentence

| Sentence (Section) | Precise and limited to what was checked? |
|---|---|
| "the level-2 algorithms printed so far are not correct" (2) | too broad: issue 17 |
| "the claim is true, but it needs a different algorithm from the printed ones" (2) | "true" rests on an unchecked theorem: issue 4 |
| "That condition is necessary ... It is not sufficient, for two reasons." (6.1) | yes; add that it is a reading: issue 14 |
| "The single-column test of the paper (its Lemma 17) is correct ... What fails is the step from columns to the whole puzzle." (6.1) | yes, and fair to the authors |
| "it is wrong in both directions" (6.2) | true under every reading tested; the second example is not robust: issue 2 |
| "The thesis algorithm errs in both directions: 18 ... 795 ..." (6.3) | counts are outside the thesis's model: issue 3 |
| "this is a gap in the printed proof and not a missing result" (6.3) | yes, fair; fix the attribution: issues 5 and 9 |
| "All of this concerns printed proofs. The statements themselves hold" (6.3) | "hold" for level 2 rests on Theorem A; the thesis's model is not covered by Section 5: issue 11 |
| "my reading of its algorithm should be checked by someone who reads Japanese well" (6.3) | yes, and it should stay |

The tone is restrained throughout. Nothing in Section 6 is insulting or speculative about the
authors.

## Unresolved

* Marx (2008) was not opened. Whether it proves completeness of EXISTS EXISTS! 3SAT is known
  only through the compendium.
* The lemma number "6.1" of Droste and Gastin in the journal version was not checked (author
  preprint only).
* Elgot's page range (21-51 or 21-52) and the Trakhtenbrot record were not re-retrieved.
* The Japanese texts were read by AI only. I read the decisive pages of Chapter 4 as images
  (PDF pages 25 to 29 and 31) and the rest from extracted text. A reader of Japanese should
  confirm the translation of rule (a), in particular "v_{i,j} から出る2本の辺のラベルが0でないとき".
* The bit-level argument of issue 1 is mine and is checked by program for levels 1 to 3 only.
* The content of the March 2025 talk by Irino, Kamata and Uehara is unknown. It may contain a
  third level-2 algorithm.
* I did not check the thesis's twelve pattern tables entry by entry; I found one wrong entry
  (pattern 6) while checking the examples.
* The IPSJ record URL was not re-retrieved by me.
