# Novelty check for the bookworm note

Done 24 November 2026. Checks `research/bookworm/bookworm_in_p.md` (draft v0.1) against the
literature.

Subject: Open Question 3 of Chapman, Chung, Demaine, Irino, Hendrickson, Kamata, Uehara,
"A Bookworm Climbs up the Polynomial Hierarchy: Meta-Restoration Complexity in Arithmetic
Puzzles", FUN 2026, LIPIcs 366, 12:1-12:15, doi:10.4230/LIPIcs.FUN.2026.12 ("the FUN paper"),
and the two claims of the note:

* (i) level-k additive / subtractive restoration is in P for every fixed k;
* (ii) the level-2 algorithm printed in Section 6.2 of the FUN paper, and the argument printed
  for its Lemma 13, are not correct.

Rule followed: every source below was opened in this session; nothing is cited from memory.
"Record only" means the bibliographic record was retrieved but the text was not read.
Statements marked **my own** are my analysis, not something a source says.

## Summary

| Question | Answer |
|---|---|
| Open Question 3 already answered? | **No source found.** No citing paper, no later version, no erratum, no follow-up by the authors (searched up to 24 Nov 2026). |
| Problem with Section 6.2 / Lemma 13 already pointed out? | **No source found.** |
| Is everything in the note new? | **No.** Two things in the note are already in earlier work by the paper's own authors, which the note does not cite: the uniqueness test (the note's Theorem B) and the "more addends" remark at level 1. See 1.2. |
| Biggest finding | The first author-side version of the level-2 algorithm is in **Yota Irino's 2025 JAIST master's thesis** (Japanese). It is a different algorithm from the one printed in the FUN paper, and the thesis already asks the level-k question as future work. |

## 1. Has Open Question 3 been answered?

### 1.1 Citing papers, later versions, errata: none found

| Source opened | What it shows |
|---|---|
| DataCite, https://api.datacite.org/dois/10.4230/LIPIcs.FUN.2026.12 | Registered 2026-05-15, never updated since. citationCount 0, versionCount 0, versionOfCount 0. Related identifiers are only "IsPartOf" and "Cites". Size 1,972,032 bytes: identical to the local PDF, so the local copy is the published version. |
| DROPS page, https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FUN.2026.12 | Published 2026-05-15. No erratum, corrigendum, "related version", arXiv link or supplementary material on the page. |
| OpenAlex, https://api.openalex.org/works/doi:10.4230/LIPIcs.FUN.2026.12 (work W7161306917) | cited_by_count 1. The one citing "work" is W7161231306, the proceedings front matter and table of contents (doi 10.4230/lipics.fun.2026.0), found with `filter=cites:W7161306917&include_xpac=true`. Not a real citation. |
| Semantic Scholar API, paper DOI:10.4230/LIPIcs.FUN.2026.12 | citationCount 0. |
| Crossref, https://api.crossref.org/works/10.4230/LIPIcs.FUN.2026.12 | 404: the DOI is registered with DataCite, not Crossref. |
| arXiv API (export.arxiv.org), 12 queries: "meta-restoration", "arithmetical restoration(s)", bookworm + "polynomial hierarchy", mushikui, cryptarithm + complexity, "uniqueness quantifier" + "polynomial hierarchy", and others | No arXiv version of the paper and no follow-up. (The API searches titles and abstracts, not full text.) |
| Erik Demaine's page for the paper, https://erikdemaine.org/papers/Bookworm_FUN2026/ (last updated 16 Nov 2026), and his full list https://erikdemaine.org/papers/ | Only the LIPIcs version. No journal version, no update or erratum note, no related paper. Gives the conference dates: Porquerolles, 18-22 May 2026. |
| Ryuhei Uehara's lists, https://www.jaist.ac.jp/~uehara/pub/ (conf.html, tech.html, papers.html) | Current to November 2026 (they contain an arXiv item dated 2026/11/03). On this topic they list only the FUN paper, the 2024 report and a March 2025 talk (1.2). No journal version, no follow-up. |
| JCDCG^3 2026 (7-10 Sept 2026), https://sites.google.com/view/jcdcggg2026 : programme PDF and accepted-talks PDF | No talk on restorations, cryptarithms, bookworm or arithmetic puzzles. |
| IPSJ digital library search for 虫食い算 (ipsj.ixsq.nii.ac.jp), JAIST repository search for 虫食い算 (jaist.repo.nii.ac.jp), CiNii Research search (cir.nii.ac.jp) | Only the 2024 report and the 2025 thesis below. Nothing newer. |
| OpenAlex text search from 2025-01-01 for "arithmetical restoration(s)", "level-k" restoration puzzle, cryptarithm; and all 2025-2026 works of Chapman, Chung, Irino, Hendrickson, Kamata | Only the thesis and the FUN paper are relevant. |
| Web search, 9 queries in English and Japanese (title; "meta-restoration"; "level-k"; 2重虫食い算; erratum / counterexample; talks, blogs, slides; JCDCG^3 2025 and 2026) | Only the paper, the thesis and the 2024 report come back. The JCDCG^3 2025 programme was not found. |

### 1.2 Earlier versions by the authors (not cited in the note)

**(A) IPSJ technical report, 2024.** 入野耀太, 鎌田斗南, 上原隆平, 虫食い算と覆面算の計算複雑性について
(On the Computational Complexity of Arithmetical Restorations and Cryptarithms), 情報処理学会
研究報告アルゴリズム(AL), Vol. 2024-AL-199, No. 6, pp. 1-8. Record:
https://ipsj.ixsq.nii.ac.jp/records/238533 (publication date there 2024-08-29; the PDF header
says 2024/9/6; Uehara's list numbers it "2024-AL-199-03"). Open-access PDF opened and searched.
Level 1 only. Theorem 2.4: linear-time decision and construction for additive restorations.
**Corollary 2.5: the number of solutions can be counted in linear time** (2.6 and 2.7:
subtraction). No double restorations. I found the statement but no explicit counting
recurrence in the report text.

**(B) Talk, March 2025.** 入野, 鎌田, 上原, 覆面算と虫食い算, 2重虫食い算の計算複雑性について,
組合せゲーム・パズルプロジェクト, 2025/03/08-09. Known only from Uehara's list (tech.html). No
abstract or slides found.

**(C) Master's thesis, March 2025.** 入野耀太 (Irino, Yota), 覆面算・虫食い算の計算複雑性に関する研究
(On the Computational Complexity of Arithmetical Restorations and Cryptarithms), master's
thesis, Japan Advanced Institute of Science and Technology, March 2025 (repository date
2025-04-15), supervisor 上原隆平. http://hdl.handle.net/10119/19825 , which resolves to
https://jaist.repo.nii.ac.jp/records/2009297 . 35 pages, Japanese. Full text read (machine text
extraction, my translation).

* **Theorem 3.4 / 3.5:** additive (subtractive) restorations: decision, construction of a
  solution **and counting of the solutions** in O(m log n). Section 3.1.4 gives the counting
  recurrence explicitly: each carry transition is labelled with the number of column fillings,
  and dp[i+1][j] is the sum of label times dp[i][.] over the two incoming carries.
* **Theorem 3.9:** the same for k addends in O(k^3 m log n).
* **Chapter 4, Theorem 4.2:** an O(m log n) algorithm for the double restoration
  (2重虫食い算) with addition. This is the first version of the FUN paper's Section 6.2. It is
  **not the same algorithm** (see 2.2). Its informal description of the puzzle lets a level-2
  blank be filled with a digit *or with a level-1 blank*; its formal Definition 4.1, like the
  FUN paper and the note, uses digits only.
* **Section 5.3 (future work)**, my translation: "When this double restoration is extended
  further to triple, quadruple and so on, whether the complexity of these problems has a
  hierarchical structure is an interesting question." So the level-k question was open in
  March 2025 as well.

Consequences for the note:

1. **Theorem B (the uniqueness test) is not new.** Counting the solutions with a dynamic
   programme over the carry, hence testing "exactly one", is in (C) Theorem 3.4 and stated in
   (A) Corollary 2.5, with a better running time (O(m log n) against the note's O(n^3 m)).
2. **The "more addends" remark** is (C) Theorem 3.9 at level 1.
3. The note says "No longer version of the paper was found". That sentence should now name
   (A) and (C).

## 2. Has anyone pointed out a problem with Section 6.2 or Lemma 13?

### 2.1 Nothing found

No erratum on DROPS, no version change in DataCite, no note on Demaine's or Uehara's pages, no
citing paper, no hit for erratum / corrigendum / counterexample searches.

### 2.2 The thesis has a different level-2 algorithm

Thesis, proof of Theorem 4.2 (my summary): columns with a level-2 blank are "black", the
others "white".

* White column: label each carry transition with the number of fillings (as in Theorem 3.4).
  Then set a label to 0 if (a) both transitions leaving the same vertex are non-zero, or
  (b) the label is 2 or more.
* Black column: label a transition 1 if some digits for the level-2 blanks make the level-1
  blanks of that column unique for that carry-in and carry-out (Lemma 4.4, proved by a table of
  12 column patterns).
* Answer yes if some path from carry 0 to carry 0 has label product 1.

The FUN paper's Section 6.2 keeps the black-column rule, applies the same rule to all columns,
and has no rule (a). So the FUN text is a simplification of the thesis algorithm.

**My own check (not from a source).** I transcribed the thesis algorithm into the note's model
and compared it with the project's own `brute_force` and `printed_level2`:

| Instance (base 10; `_` level-1 blank, `A` level-2 blank) | Definition | Thesis algorithm | FUN Section 6.2 as printed |
|---|---|---|---|
| `10_ + 10_ = 2_0` (the note's example) | no | **no (correct)** | yes (wrong) |
| `10A + 10_ = 2__` | no | yes (wrong) | yes (wrong) |
| `10_ + 10_ = 200` | yes | no (wrong) | yes |
| `1A0_ + 100_ = 2500` | yes | no (wrong) | yes |

Second row by hand: for every digit A the units column has 10 fillings (one per value of the
blank below it) and the tens column accepts either carry, so there are 10 solutions and the
answer is no; both algorithms see only the path with A = 9 and carry 0. On 20,000 random small
instances (bases 2-5, 1-3 columns) my transcription of the thesis algorithm gave 100 wrong
"yes" and 1,817 wrong "no"; the FUN version gave 596 wrong "yes" and 0 wrong "no".

Limits of this check: it is my reading of a Japanese text; the thesis forbids leading zeros
and the note's model does not (the four examples have written non-zero leading digits, so
they are not affected); the wrong "no" answers depend on reading rule (a) literally. The
script is temporary:
`/private/tmp/claude-501/-Users-eduardistrate-Documents-coding-in-plain-english-final-project/e813d438-7f1d-4298-8c02-81e046176b3d/scratchpad/scripts/thesis_level2.py`.
**Re-run these figures before quoting them.**

Consequences for the note:

1. Claim (ii) about the printed Section 6.2 stands and appears to be new.
2. **The note's only counterexample has no level-2 blank, and the thesis version of the
   algorithm answers it correctly.** A referee who knows the thesis could say the FUN text is
   only an abbreviated description. Add a counterexample with a level-2 blank that defeats
   both versions, for example `10A + 10_ = 2__`.
3. **Lemma 13: soften the wording.** The proof printed in the FUN paper is indeed only the
   existence test. But a correct proof of the statement (count the solutions) was already
   written by the same authors in (C) and stated in (A). So this is a gap in the printed text,
   not a missing result, and the fix should be credited to them.

## 3. References a referee would expect

Records retrieved from the Crossref API (https://api.crossref.org/works/DOI) unless another
source is named.

### (a) Arithmetic puzzles

| Reference, exactly as retrieved | Relevance | Checked |
|---|---|---|
| Tomomi Matsui. NP-completeness of Arithmetical Restorations. Journal of Information Processing 21(3):402-404, 2013. doi:10.2197/ipsjjip.21.402 | Hardness of the multiplication version; the base of the FUN paper's Theorem 1. | Record only. Crossref gives the year only (the FUN paper says July 2013). |
| Irino, Kamata, Uehara 2024, item (A) above. No DOI. | Prior counting result for level 1. | PDF read. |
| Irino 2025, item (C) above. No DOI; handle 10119/19825. | Prior counting algorithm, k addends, first level-2 algorithm, level-k question. | PDF read. |
| Erik D. Demaine, Fermi Ma, Ariel Schvartzman, Erik Waingarten, Scott Aaronson. The fewest clues problem. Theoretical Computer Science 748:28-39, 2018. doi:10.1016/j.tcs.2018.01.020. Conference version: The Fewest Clues Problem, FUN 2016, LIPIcs 49, 12:1-12:12, doi:10.4230/LIPIcs.FUN.2016.12 (DataCite record) | The standard earlier framework for "add clues so that the solution is unique", the same quantifier shape as level 2. Abstract: such versions of 3SAT and several puzzles are Sigma_2^P-complete, and "even problems in P have difficult FCP versions". This is why level 2 of an easy puzzle is not automatically easy. The thesis mentions this framework; the FUN paper does not cite it. | Abstract read (DataCite). |
| D Epstein [sic in Crossref; the author is David Eppstein]. On the NP-completeness of cryptarithms. ACM SIGACT News 18(3):38-40, 1987. doi:10.1145/24658.24662 | Already cited by the FUN paper. | Record only. |

### (b) Counting up to a threshold keeps a word language regular

| Reference | Relevance | Checked |
|---|---|---|
| Manfred Droste, Paul Gastin. Weighted automata and weighted logics. Theoretical Computer Science 380(1-2):69-86, 2007. doi:10.1016/j.tcs.2007.02.055 | **Lemma 6.1: "Let K be a locally finite semiring. Then any recognizable series S : A* -> K is a recognizable step function."** Numbers capped at 2 form a finite semiring, so "the capped number of accepting runs is 1" defines a regular language. This is the general fact behind the note's Section 4.1, at every level. | Lemma read in the authors' copy, https://www.informatik.uni-leipzig.de/theo/pers/droste/papers/Droste-Gastin-weighted-logic-TCS.pdf (pdf page 17). |
| Manfred Droste, Werner Kuich, Heiko Vogler (eds.). Handbook of Weighted Automata. Springer, 2009. doi:10.1007/978-3-642-01492-5. Chapter: Droste, Gastin, Weighted Automata and Weighted Logics, pp. 175-211, doi:10.1007/978-3-642-01492-5_5 | Textbook form of the same material. | Record only. |
| J. Richard Büchi. Weak Second-Order Arithmetic and Finite Automata. Mathematical Logic Quarterly 6(1-6):66-92, 1960. doi:10.1002/malq.19600060105 (Crossref uses the journal's present name) | Regular = definable in monadic second-order logic on words. "Exactly one X with P(X)" can be written in that logic, so for a fixed base and fixed k the level-k question is a regular property of the row of columns. | Record only. Droste and Gastin's introduction (read) states the theorem and credits Büchi and Elgot. |
| Calvin C. Elgot. Decision problems of finite automata design and related arithmetics. Transactions of the American Mathematical Society 98(1):21-51, 1961. doi:10.1090/S0002-9947-1961-0139530-9 | Same theorem. | Record only. |
| B. A. Trahtenbrot [sic]. Finite automata and the logic of one-place predicates. American Mathematical Society Translations: Series 2, pp. 23-55, 1966. doi:10.1090/trans2/059/02 | Same theorem (third independent source). | Record only; Crossref gives no volume number. |
| Wolfgang Thomas. Languages, Automata, and Logic. In: Handbook of Formal Languages, pp. 389-455, Springer, 1997. doi:10.1007/978-3-642-59126-6_7 | Standard survey for the theorem. | Record only. |
| R. E. Stearns, H. B. Hunt III. On the Equivalence and Containment Problems for Unambiguous Regular Expressions, Regular Grammars and Finite Automata. SIAM Journal on Computing 14(3):598-611, 1985. doi:10.1137/0214044 | Automata with exactly one accepting run. | Record only; relevance stated from the title. |
| Andreas Weber, Helmut Seidl. On the degree of ambiguity of finite automata. Theoretical Computer Science 88(2):325-349, 1991. doi:10.1016/0304-3975(91)90381-B | Counting accepting runs of an automaton. | Record only; relevance stated from the title. |

Also retrieved, record only: M.P. Schützenberger, On the definition of a family of automata,
Information and Control 4(2-3):245-270, 1961, doi:10.1016/S0019-9958(61)80020-X; Wolfgang
Thomas, Classifying regular events in symbolic logic, Journal of Computer and System Sciences
25(3):360-376, 1982, doi:10.1016/0022-0000(82)90016-2; Howard Straubing, Finite Automata,
Formal Logic, and Circuit Complexity, Birkhäuser, 1994, doi:10.1007/978-1-4612-0289-9.

**My own remark, important for a referee.** For a *fixed base* and fixed k, "solvable in
linear time" follows at once from Büchi's theorem as described above. What the note adds is an
algorithm whose number of states does not depend on the base and whose running time is
polynomial in n, plus explicit bounds. The note should say so itself.

### (c) Nested "exactly one" quantifiers and unique-solution classes

| Reference | Relevance | Checked |
|---|---|---|
| Dániel Marx. Complexity of unique list colorability. Theoretical Computer Science 401(1-3):62-76, 2008. doi:10.1016/j.tcs.2008.03.018 | Earlier Sigma_2^P-completeness for an "exists, exists exactly one" problem. The Schaefer-Umans compendium credits to it the entry "[L21] ∃∃!-3SAT. Given: 3-CNF formula ϕ. ... Question: Is ∃x∃!yϕ(x,y) true? Reference: Marx [52]. Comments: Σp2-complete." That is the FUN paper's level-2 SAT (restricted to 3-CNF), which the paper proves without citing. | Abstract (Semantic Scholar API) and compendium entry read. |
| Marcus Schaefer, Christopher Umans. Completeness in the Polynomial-Time Hierarchy: A Compendium. Version dated October 5, 2008, https://ovid.cs.depaul.edu/documents/phcom.pdf | Entries L21, L23, L24, GT21, GT24 are all of the "exists ... unique" kind. | PDF read. Journal record **not verified**: Crossref doi:10.1145/582475.582484 is ACM SIGACT News 33(3):32-49, 2002, but names only the complexity column and its editor. |
| Hamed Hatami, Hossein Maserrat. On the computational complexity of defining sets. Discrete Applied Mathematics 149(1-3):101-110, 2005. doi:10.1016/j.dam.2005.03.004 | "Defining sets": partial assignments with a unique extension; shown Sigma_2-complete for formulas and graph colourings. | Abstract read (Semantic Scholar API). |
| Andreas Blass, Yuri Gurevich. On the unique satisfiability problem. Information and Control 55(1-3):80-88, 1982. doi:10.1016/S0019-9958(82)90439-9 | Source of the class US: accept iff exactly one accepting path. This is the paper's "exactly one" quantifier. | Record only. The definition of US was read on https://complexityzoo.net/Complexity_Zoo:U , which says "Defined in [BG82]"; that this key is this paper is my inference. |
| Leslie G. Valiant. Relative complexity of checking and evaluating. Information Processing Letters 5(1):20-23, 1976. doi:10.1016/0020-0190(76)90097-1 | Usual citation for UP (at most one accepting path, a promise). | Record only. |
| L.G. Valiant, V.V. Vazirani. NP is as easy as detecting unique solutions. Theoretical Computer Science 47:85-93, 1986. doi:10.1016/0304-3975(86)90135-0 | Unique solutions versus NP. | Record only. |
| C.H. Papadimitriou, M. Yannakakis. The complexity of facets (and some facets of complexity). Journal of Computer and System Sciences 28(2):244-259, 1984. doi:10.1016/0022-0000(84)90068-0 | Usual citation for the complexity of unique satisfiability. | Record only. |
| Shin Aida, Marcel Crasmaru, Kenneth Regan, Osamu Watanabe. Games with Uniqueness Properties. Theory of Computing Systems 37(1):29-47, 2004. doi:10.1007/s00224-003-1105-7. (Conference version: Games with a Uniqueness Property, LNCS, pp. 396-407, 2002, doi:10.1007/3-540-45841-7_32) | Alternating quantifiers where the winning strategy must be unique; relates such games to the class UAP. Different from the paper's hierarchy (my reading): a promise that a winning strategy, if any, is unique, not an "exactly one" test. | Abstract read in the author copy, https://cse.buffalo.edu/~regan/papers/pdf/ACRW03.pdf . |
| Rolf Niedermeier, Peter Rossmanith. Unambiguous computations and locally definable acceptance types. Theoretical Computer Science 194(1-2):137-161, 1998. doi:10.1016/S0304-3975(97)00005-4 | Unambiguous alternation and promise hierarchies; class UAP. | Abstract read (Semantic Scholar API). |
| Lane A. Hemaspaandra, Jörg Rothe. Unambiguous Computation: Boolean Hierarchies and Sparse Turing-Complete Sets. SIAM Journal on Computing 26(3):634-653, 1997. doi:10.1137/S0097539794261970 | Unambiguous polynomial hierarchy. | Abstract read (OpenAlex). |
| K.-J. Lange, P. Rossmanith. Unambiguous polynomial hierarchies and exponential size. Proceedings of IEEE 9th Annual Conference on Structure in Complexity Theory, pp. 106-115. doi:10.1109/SCT.1994.315812 | Same topic. | Record only; Crossref gives no year. |
| Klaus W. Wagner. The complexity of combinatorial problems with succinct input representation. Acta Informatica 23(3):325-356, 1986. doi:10.1007/BF00289117. Jacobo Torán. Complexity classes defined by counting quantifiers. Journal of the ACM 38(3):752-773, 1991. doi:10.1145/116825.116858 | Counting quantifiers and the counting hierarchy; relevant to the paper's Open Question 1 ("exactly two", "exactly half"), not to Question 3. | Torán: abstract read (OpenAlex). Wagner: record only. |

Also retrieved, record only: Larry J. Stockmeyer, The polynomial-time hierarchy, Theoretical
Computer Science 3(1):1-22, 1976, doi:10.1016/0304-3975(76)90061-X; Celia Wrathall, Complete
sets and the polynomial-time hierarchy, Theoretical Computer Science 3(1):23-33, 1976,
doi:10.1016/0304-3975(76)90062-1; Lane A. Hemaspaandra, Mitsunori Ogihara, The Complexity
Theory Companion, Springer, 2002, doi:10.1007/978-3-662-04880-1.

## 4. How confident can one be?

**Claim (i), level k in P for fixed k.**

* That it has not been published: fairly confident. Every index that could be reached shows
  no citing work and no follow-up, and the authors' own lists, current to November 2026, show
  none. The authors' 2025 thesis still lists the question as open.
* It is new as a stated result, not as a technique. For a fixed base it is a textbook
  consequence of Büchi's theorem (3b). Expect a referee to call it an expected answer with a
  short proof. The explicit algorithm, uniform in the base, and the bounds are the contribution.
* **Weak point: the running time O(C_k n^3 m) is polynomial in n, not in the number of digits
  of n.** The authors' earlier results are stated as O(m log n). The FUN paper itself states
  O(nm), so the note matches the paper's own standard, but a referee can say that Question 3
  is answered only up to this point. The note already lists this as open; it should be stated
  next to Theorem A, not only in Section 6.
* Theorem B and the k-addend remark are not new (1.2).

**Claim (ii), the printed level-2 algorithm is wrong.**

* That nobody has said so in print: fairly confident, same evidence.
* The claim is about the printed text and is easy to verify by hand. It needs the
  adjustments in 2.2: a counterexample with a level-2 blank, and softer wording on Lemma 13.

**What could not be checked.**

* DBLP: blocked by a bot check, both for direct requests and for the page reader.
* Google Scholar "cited by": not available to me.
* MIT DSpace (theses of the MIT authors): the search API returned HTTP 429. The MIT authors'
  2025-2026 works were checked through OpenAlex only.
* The JCDCG^3 2026 abstracts book (81 MB PDF): downloaded but not searched; the programme and
  the accepted-talk list were.
* The March 2025 talk (B): title only. FUN 2026 slides or recordings: not looked for.
* Publisher pages at ScienceDirect and Springer refused automated access, hence "record
  only" in Section 3.
* Programmes of IEICE COMP, the LA symposium and similar Japanese meetings were not opened
  one by one; they are covered only through Uehara's own list.
* Preprints not yet indexed, papers under review, social media and private communication
  cannot be seen. The authors are the people most likely to have an unpublished answer;
  **writing to them is the only way to close this gap.**
* The thesis and the 2024 report were read through machine text extraction and my own
  translation from Japanese; figures and tables were not inspected.

## Source log (all opened 24 Nov 2026)

* https://api.datacite.org/dois/10.4230/LIPIcs.FUN.2026.12 ; https://api.datacite.org/dois/10.4230/LIPIcs.FUN.2016.12
* https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FUN.2026.12
* https://api.openalex.org/works/doi:10.4230/LIPIcs.FUN.2026.12 ; https://api.openalex.org/works?filter=cites:W7161306917 (with and without include_xpac=true) ; https://api.openalex.org/works/W7007439139 ; author and text searches
* https://api.semanticscholar.org/graph/v1/paper/DOI:10.4230/LIPIcs.FUN.2026.12 and abstracts of the Section 3 items named there
* http://export.arxiv.org/api/query (12 queries)
* https://erikdemaine.org/papers/Bookworm_FUN2026/ ; https://erikdemaine.org/papers/
* https://www.jaist.ac.jp/~uehara/pub/index.html , tech.html, conf.html, papers.html
* http://hdl.handle.net/10119/19825 -> https://jaist.repo.nii.ac.jp/records/2009297 (paper.pdf, abstract.pdf)
* https://ipsj.ixsq.nii.ac.jp/records/238533 (IPSJ-AL24199006.pdf) ; IPSJ and JAIST repository searches ; https://cir.nii.ac.jp/opensearch/all
* https://sites.google.com/view/jcdcggg2026 (programme and accepted-talks PDFs)
* https://api.crossref.org/works/... for every DOI in Section 3
* https://www.informatik.uni-leipzig.de/theo/pers/droste/papers/Droste-Gastin-weighted-logic-TCS.pdf
* https://ovid.cs.depaul.edu/documents/phcom.pdf
* https://cse.buffalo.edu/~regan/publications.html ; https://cse.buffalo.edu/~regan/papers/pdf/ACRW03.pdf
* https://complexityzoo.net/Complexity_Zoo:U
* Failed: dblp.org and mirrors (bot check), dspace.mit.edu (429), link.springer.com (login redirect), sciencedirect.com (403), inria.hal.science (bot check), deepblue.lib.umich.edu (403), opus.bibliothek.uni-augsburg.de (timeout)

Temporary downloads (thesis, IPSJ report, compendium, Droste-Gastin, JCDCG^3 files) are under
`/private/tmp/claude-501/-Users-eduardistrate-Documents-coding-in-plain-english-final-project/e813d438-7f1d-4298-8c02-81e046176b3d/scratchpad/`
and may be cleared; copy the thesis and the report into `references/papers/` if they are to
be cited.
