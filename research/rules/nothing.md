# All or Nothing (puzz.link id `nothing`): the rules exactly as the engine checks them

Written 18 November 2026. Engine: pzprjs commit `028ca1e6115fc8009eed67c0dbb6c01f8a56aaad` (15 Nov 2026).
Every statement about the engine below was settled by reading that code; the code was not executed.
The specification is also available in executable form, `research/rules/nothing_fixture_check.py`,
and that validator agrees with all 8 of the engine's own test boards (section 8).

Short version. An instance is a rectangular grid plus a set of region borders on inner grid edges.
An answer is a set of line segments joining neighbouring cells. The engine accepts an answer exactly
when it passes seven checks, in this order: no branch, no crossing, every region crossed at most
twice, no region partly visited, no two edge-adjacent regions both unvisited, no dead end, at most
one connected set of lines. There are no numbers, no variant flags and no removed cells. Two things
are easy to miss: the engine never requires a line to exist, so the empty answer is accepted on a
board with a single region; and "visited more than once" is a count of crossed borders, which
differs from the textbook reading only when a border does not separate two regions.

---

## 0. Sources and how they were read

| # | Source | Where | How read |
|---|---|---|---|
| 1 | Engine answer check | `references/pzprjs_excerpts/country.js` and `Answer.js` (verified identical to `src/variety/country.js` and `src/variety-common/Answer.js` of the clone); everything else from the full clone, written `src/...` below | read, not executed |
| 2 | Official rules text | `references/pzprjs_excerpts/rules.en.excerpt.yaml` line 3 (= clone `src-ui/res/rules.en.yaml:293`); Japanese text `src-ui/res/rules.ja.yaml:253` | read |
| 3 | Inventor's statement | Naoki Inaba, <http://inabapuzzle.com/honkaku/nothing.pdf> (one page titled オールｏｒナッシング, signed 作・稲葉直貴), opened 18 Nov 2026 | the PDF's text layer drops most kanji, so the rules were read from a rendering of the page |
| 4 | Source paper | `references/paper_2510.21938_source/main.tex`, subsection "All or Nothing", lines 264-360 | read |

How source 3 was found: <https://www.janko.at/Raetsel/Naoki/All-Or-Nothing.htm> (links to the PDF, dates the
puzzle 2003-01-18, quotes the same three Japanese sentences) and
<https://wpcunofficial.miraheze.org/wiki/All_or_Nothing> ("Invented by Naoki Inaba (Japan) in 2003 ... First
appeared on his website", reference: the same PDF). Both are secondary and are used for nothing else.

Live site, checked 18 Nov 2026. puzz.link serves build `0fdc47e4c63218adf832b5ad3057b4c6282faa0d`, which is
not the cloned commit. For this genre the two are the same: the checklist, the three genre functions, the
shared checks, the region and line graph predicates, the rules strings and all test boards are textually
identical (files <https://puzz.link/js/pzpr-variety/country.js>, <https://puzz.link/js/pzpr.js>,
<https://puzz.link/js/pzpr-samples/nothing.js>, read as text). The rules page
<https://puzz.link/rules.html?nothing> is filled in by script from the third file.

Notation for code references: `country.js:1111-1124` means lines 1111 to 1124 of the excerpt;
`Answer.js` is the excerpt (shared checks); `src/puzzle/Answer.js` is a different file (the check runner).

---

## 1. Instance

### 1.1 Data

* **Board.** Integers R >= 1 (rows) and C >= 1 (columns). **Cells** are the pairs (r, c), 0 <= r < R,
  0 <= c < C; r counts from the top, c from the left.
* **Edges.** Two cells are *neighbours* when they share a side (|r - r'| + |c - c'| = 1). An *edge* is an
  unordered pair of neighbouring cells. E is the set of all edges; |E| = R(C-1) + C(R-1).
  There is no edge on the outer frame.
* **Instance.** A triple (R, C, B) with B any subset of E. The edges in B are the *region borders*.

Engine names: an edge is a `Border` object; region border means `border.ques === 1`. The board class sets
`hasborder: 1` (`country.js:380-382`), so only the 2RC - R - C inner borders exist as objects
(`src/puzzle/Board.js:189-199`, `287-334`). Cell (r, c) sits at engine coordinates (bx, by) = (2c+1, 2r+1)
and has id rC + c; the edge between (r, c) and (r, c+1) is the border at (2c+2, 2r+1); the edge between
(r, c) and (r+1, c) is the border at (2c+1, 2r+2) (`Board.js:260-273`, `542-571`).

### 1.2 Regions (derived, not stored)

Let G_B be the graph on the cells whose edges are E minus B. The **regions** are the connected components
of G_B. So a region is a maximal set of cells that can be walked through without crossing a border.

Engine: `AreaRoomGraph`, enabled for this genre (`country.js:457-459`); a cell is a node unless
`ques === 7`, which never happens here (`src/puzzle/AreaManager.js:250-252`); two neighbouring cells are
linked when the border between them is not a border, `!border.isBorder()` (`AreaManager.js:253-255`),
where `isBorder()` is `ques > 0 || qans > 0` (`src/puzzle/Piece.js:945-947`; `qans` is never set in this genre).

A border {x, y} in B is **separating** if x and y lie in different regions and **inner** if they lie in
the same region (a wall that ends in mid-air, or that fails to close). An instance is **proper** if every
border is separating; then B is exactly the set of edges between different regions, and the instance is
the same thing as a partition of the grid into connected regions (polyominoes).

### 1.3 What the editor allows

| Item | Allowed | Evidence |
|---|---|---|
| Size | any R, C >= 1; the new-board form limits both to 1..999; default board 10 x 10 | `src-ui/p.html:590,594`; `src/puzzle/Board.js:83-84` (the 8 x 8 override at `country.js:383-386` does not list `nothing`) |
| Borders | any subset of the inner edges, toggled one edge at a time; inner (non-separating) borders are not prevented or cleaned up | edit modes `["border","clear","info-line"]`, `country.js:63-64`; `country.js:211-214`; `src/variety-common/MouseInput.js:673-697`; `Piece.js:948-955` |
| Numbers, symbols | none (see 4, row "numbers") | `country.js:63-64`; paint draws numbers only for other genres, `country.js:558-565` |
| Removed or shaded cells | none | no `empty` edit mode (`country.js:63-64`, compare `country.js:56-61`); the URL and file decoders for this genre cannot produce `ques = 7` (`country.js:739-773`, `842-867`) |
| Outer frame | carries no data | `hasborder: 1`, above |
| Variant flags | none | section 4 |

An instance travels as a URL, `nothing/<cols>/<rows>/<body>` (borders only), or inside a pzprv3 file
(section 7).

---

## 2. Solution object

* **Answer.** A subset L of E: the edges that carry a *line segment*. A segment on edge {x, y} is drawn
  from the centre of x to the centre of y. Engine: `border.line` (0 or 1; `Piece.js:34`, `916-924`).
* **What the solver can draw.** Any edge may carry a segment, including edges that are region borders;
  nothing restricts line input in this genre (`src/variety-common/MouseInput.js:728-767`;
  `Piece.js:887-894`, `982-988` with `enableLineNG` false, since `country.js:360-362` does not list `nothing`).
* **Auxiliary marks, never read by any check.** A cross on an edge (`border.qsub = 2`,
  `MouseInput.js:838-864`) and a colour on all cells of a region (`cell.qsub` 1 = grey "unused",
  2 = yellow "used"; `country.js:82-106`, `731-734`).
* **Same solution.** Two answers are the same solution exactly when they have the same set L. The loop has
  no direction and no starting point, and marks do not count. The engine stores no reference solution: any
  L that passes the checks is reported as complete (`src/puzzle/Answer.js:97-114`, `128-146`), so the number
  of solutions of an instance is the number of accepted sets L.

---

## 3. Validity

### 3.1 Terms

All terms are relative to an instance (R, C, B) and an answer L.

* **Degree.** deg(x) = number of edges of L that contain cell x (0 to 4). Engine: `cell.lcnt`
  (`src/puzzle/LineManager.js:88-118`; an edge counts when `border.isLine()`, i.e. `line > 0`, `Piece.js:916-918`).
* **Line component.** A connected component of the graph whose vertices are the cells of degree > 0 and
  whose edges are L. Engine: `board.linegraph.components` (`LineManager.js:57-62`; `isLineCross` is false,
  `LineManager.js:21`, so a cell is a single vertex even where lines cross).
* **Loop.** When every degree is 0 or 2 and there is exactly one line component, L is the edge set of one
  simple cycle of the grid graph. Its cells are the *loop cells*. Two loop cells are **consecutive** when a
  segment joins them.
* **Visit.** A region is **visited** (the engine and the rules text say *used*) when it contains at least
  one cell of degree > 0, and **unused** when all its cells have degree 0. It is **fully visited** when all
  its cells have degree 2. One *visit* of a region by a loop is a maximal run of consecutive loop cells
  inside the region.
* **Crossing count.** For a region P,
  cross(P) = sum over the cells x of P of the number of edges e in (B intersect L) with x in e.
  A separating border with a segment counts 1 for each of its two regions; an inner border of P with a
  segment counts 2 for P.
* **Adjacent regions.** Two different regions P and Q are adjacent when some edge {x, y} of E has x in P
  and y in Q (such an edge is necessarily a border). Touching at a corner only is not adjacency.

### 3.2 The seven conditions

The checklist is `country.js:1111-1124`. L is **accepted** when all seven hold.

| # | Condition | Engine check, failure code | Enforced at |
|---|---|---|---|
| V1 | No cell has degree 3. | `checkBranchLine`, `lnBranch` | `Answer.js:393-395`, `410-420` |
| V2 | No cell has degree 4. | `checkCrossLine`, `lnCross` | `Answer.js:390-392`, `410-420` |
| V3 | Every region P has cross(P) <= 2. | `checkRoomPassOnce`, `bkPassTwice` | `country.js:1169-1205` (test at 1179-1193, threshold `cnt <= 2` at 1195) |
| V4 | No region contains both a cell of degree 2 and a cell of degree 0. | `checkRegionFullyVisited`, `bkLineNe` | `country.js:1915-1950` |
| V5 | No two adjacent regions are both unused. | `checkSideAreaUnused`, `cbNoLine` | `country.js:1898-1913`; `Answer.js:720-736`; `src/puzzle/AreaManager.js:389-416` |
| V6 | No cell has degree 1. | `checkDeadendLine`, `lnDeadEnd` | `Answer.js:396-398`, `410-420` |
| V7 | There is at most one line component. | `checkOneLoop`, `lnPlLoop` | `Answer.js:327-329`, `335-343` |

Exact wording of the code where it matters:

* V1, V2, V6: `checkLineCount(val, code)` fails when some cell has `lcnt === val`.
* V3: for each region, over its cells and their four sides, count the sides whose border has
  `ques === 1 && line === 1`; fail when the count exceeds 2. A side on the outer frame has no border
  object (`Piece.js:78-85` with `Board.js:542-571` return the null border) and never counts.
* V4: the code scans the cells of a region in its stored order, setting `empty` on a degree-0 cell, `used`
  on a degree-2 cell and `other` on any other degree, and stops as soon as `other` is set or both `used`
  and `empty` are set; the region fails when it ends with `used && empty && !other`. When V1, V2 and V6
  hold there is no `other` cell and this is exactly the condition in the table. See 3.5 for the rest.
* V5: `getSideAreaInfo()` lists each unordered pair of different regions that are the two sides of some
  border object; `getval` is 1 for a region none of whose cells has `lcnt > 0`, else 0; a pair fails when
  both values are 1.
* V7: fails when `linegraph.components.length > 1`. Zero components pass.

### 3.3 How the engine runs the list

* The "Check" button calls `puzzle.check(true)` (`src-ui/js/ui/MenuArea.js:426-441`): the seven checks run in
  the order above and stop at the first check that reports a failure, because the option `multierr` is off
  by default (`src/puzzle/Answer.js:97-110`; `src/puzzle/Config.js:88`). The answer is complete when no code
  was added (`src/puzzle/Answer.js:132-146`). With `multierr` on, all seven run and all codes are listed;
  acceptance is the same.
* The automatic check after each move calls `puzzle.check(false)` (`src-ui/js/ui/Timer.js:104-135`). It uses
  a reordered list in which the entry marked `+`, the dead-end check, runs first
  (`src/puzzle/Answer.js:42-65`, `99-104`). Acceptance is the same; only the code found first can differ.
* The engine's own answer test compares the first code of `puzzle.check(true)` with the expected code
  (`test/puzzle/answer_test.js:14-26` in the clone). That is the quantity section 8 reproduces.

### 3.4 Closed form

V1 to V7 hold if and only if one of the following holds.

* (a) L is empty and the instance has exactly one region.
* (b) L is the edge set of one simple cycle of the grid graph (so at least 4 cells), and, with K the set of
  loop cells:
  (i) every region is contained in K or disjoint from K;
  (ii) every region P has cross(P) <= 2;
  (iii) no two adjacent regions are both disjoint from K.

On a proper instance, (ii) says: the loop cells inside each region form at most one visit, that is, the loop
enters and leaves each region at most once. A loop that lies entirely inside one region has cross = 0 there
and is allowed. In general cross(P) = 2 * (number of visits of P) + 2 * (number of segments on inner borders
of P), counting 0 visits for a loop that never leaves P.

Why. V1, V2, V6 say every degree is 0 or 2; with V7 that leaves the empty set or one simple cycle. For the
empty set V3 and V4 hold trivially and V5 holds exactly when no two regions are adjacent; on a rectangular
grid, which is connected, that means there is one region. For a cycle, V4 is (i), V3 is (ii), V5 is (iii).
The equivalence was also confirmed by exhaustive enumeration of all line sets on 140 random boards of up to
9 cells, 39 of them with inner borders (83,775 line sets, no disagreement).

### 3.5 Note on V4 and on the first code reported

Because of the early stop described in 3.2, a region that contains a degree-1 cell may or may not be reported
by V4, depending on whether the scan meets a degree-0 and a degree-2 cell before the first degree-1 cell.
Such an answer is rejected in any case (V6), so acceptance is not affected; only the first code shown can be
`bkLineNe` instead of `lnDeadEnd`. The scan order is the region's cell list. When a puzzle is opened from a
URL or a file, that list is built by `GraphBase.rebuild` (`src/puzzle/GraphBase.js:75-115`, `429-469`, with
`AreaManager.js:22-108`): regions in order of their first cell in row-major order; inside a region, a
stack search that starts at that cell, pushes the neighbours up, left, right, down and pops the last one
pushed. After borders are edited by hand the list is updated incrementally and can be in another order.
The fixture script reproduces the rebuild order (checked against a line-by-line port of the rebuild code on
4,000 random boards); none of the 8 fixtures depends on it.

---

## 4. Edge cases

Unless a row says "fixture", the answer comes from reading the code only.

| Question | Answer | Evidence |
|---|---|---|
| Empty answer (no lines) | **Accepted when the board has exactly one region; rejected with `cbNoLine` (V5) when it has two or more.** No check requires a line to exist: the checklist has neither `checkNoLine` nor `checkLineExist`. V1, V2, V6 return at once because no cell has that degree; V3 counts 0; V4 sees only degree 0; V7 sees 0 components. V5 fails as soon as two regions are adjacent, which is always the case with two or more regions. A new 10 x 10 board has one region, so the engine reports it complete while empty. | `country.js:1111-1124`; `Answer.js:410-415`, `335-343`, `720-736`; `AreaManager.js:389-416`; compare the lists of `maxi`, `detour`, `remlen`, which do end with `checkNoLine` (`country.js:1036-1060`, `1099-1110`) |
| Loop lying entirely inside one region | Allowed. The region has cross = 0. The loop must cover every cell of that region (V4), and all other regions are then unused, so no two of them may be adjacent (V5). | `country.js:1195`; fixture 3 contains such a loop (the 6-cell ring filling the 3 x 2 region) and the engine reports only `lnPlLoop` for it, so V3, V4 and V5 pass on it |
| Variant flags | None apply. `country_empty` is switched on only for `country`, `loop_full` only for a list that does not contain `nothing`; every flag read in `country.js` is behind a test for another genre, and no check in this genre's list reads a flag. The generic URL/file prefix `v:` only marks a puzzle as a variant for the user interface (it suppresses the automatic check). `multierr` changes reporting, not acceptance. | `src/puzzle/Config.js:88`, `94-178`, `490-492`, `558-580`; `country.js:324`, `741-744`, `776-779`, `843-848`, `1158`; `src-ui/js/ui/Timer.js:111` |
| Borders that do not separate two regions (inner borders) | They can be drawn and are saved. They do not split the region and create no adjacency. A segment across one adds 2 to the crossing count of that region, because both of its cells are scanned. So a loop that stays inside the region may cross one inner border but not two, and a loop that enters and leaves the region may cross none. | `AreaManager.js:253-255`, `398-402`; `country.js:1171-1195` |
| Cells excluded from the board | Not possible in this genre; the board is always the full rectangle. | row "Removed or shaded cells" in 1.3 |
| Outer boundary | No border objects exist there. The frame is never a region border, never carries a segment, never counts in V3 and plays no part in adjacency. Regions that touch the frame are simply bounded by it. | `country.js:380-382`; `Board.js:189-199`, `542-571`; `Piece.js:78-85` |
| Regions touching only at a corner | Not adjacent. Two unused regions may touch at a corner. | `AreaManager.js:397-402` (pairs come only from the two sides of a border object) |
| One-cell regions | Allowed. A visited one-cell region has degree 2 and cross = 2. | fixtures: the test puzzle has two (cells (1,3) and (2,4)); the accepted answer visits the first and leaves the second unused |
| Numbers or other clues | None. The file format has a cell-number block that is always `.`. In edit mode a second click on a cell, or a digit key, does store a number in `cell.qnum`; it is never drawn, never put in the URL, and never read by a check. | `country.js:211-217`, `278-280`, `558-565`, `739-773`; `src/variety-common/MouseInput.js:131-151`; `src/puzzle/KeyInput.js:302-304` |
| Board with no possible loop (1 x n, n x 1) | With one region only the empty answer is accepted; with two or more regions nothing is accepted. | 3.4 |
| All regions visited | Allowed; V5 is then vacuous. | 3.2 |
| Line values other than 0 and 1 | The engine only writes 0 or 1. A hand-made file could hold another positive value; degrees and components would count it (`line > 0`) but V3 would not (`line === 1`). | `src/variety-common/FileData.js:410-418`; `Piece.js:916-918`; `country.js:1179` |
| Error text for V3 | The message is the Country Road one, "A line passes a country twice or more.", because there is no `bkPassTwice.nothing` entry and the lookup falls back to the file's first genre. | `src/res/failcode.en.json:261`, `148`, `399`; `src/puzzle/Answer.js:158-167` |

---

## 5. Differences between the sources

### 5.1 The three statements

Official text (source 2), verbatim:

> Draw lines through orthogonally adjacent cells to form a loop.
> 1. The loop cannot branch off or cross itself.
> 2. If a country is visited by the loop, it must visit all cells.
> 3. Countries cannot be visited more than once.
> 4. Two unused countries cannot be orthogonally adjacent.

Inventor (source 3), my transcription from the rendered page, then my translation:

> 1：パズル面のどのブロックも「全てのマスに線が通る」か「全く線が通らない」のいずれかの状態になるように、枝分かれのない一つのループを作る。
> 2：一つのブロックを線が二回以上通過してはいけない。
> 3：「全く線が通らない」ブロック同士は、辺で接しない。

> 1. Make a single loop without branches so that every block of the board is in one of two states: "the line
> passes through all of its cells" or "the line does not pass through it at all".
> 2. The line may not pass through one block two or more times.
> 3. Blocks that "the line does not pass through at all" do not touch each other along an edge.

The engine's Japanese rules text (`src-ui/res/rules.ja.yaml:253`) is these three sentences without the numbers.

Paper (source 4, `main.tex:265-271`), verbatim:

> In this puzzle, a rectangular grid divided into polyominoes called regions is given. The goal is to draw a
> non-crossing loop passing through orthogonally adjacent cells to satisfy the following three constraints.
> 1. If the loop visits a region, it must pass through all cells in that region.
> 2. The loop can enter and exit each region at most once.
> 3. Two unvisited regions cannot be orthogonally adjacent to each other.

and (`main.tex:357`) "The outer boundary of the puzzle is also treated as being enclosed by region boundary."

### 5.2 Rule by rule

| Engine | Official text | Inventor | Paper |
|---|---|---|---|
| V1 no branch | rule 1 | rule 1 ("without branches") | implied by "loop" |
| V2 no crossing | rule 1 | not stated; implied by "a single loop" | "non-crossing" |
| V3 cross <= 2 | rule 3 | rule 2 | constraint 2 |
| V4 all or none | rule 2 | rule 1 | constraint 1 |
| V5 unused regions not adjacent | rule 4 | rule 3 | constraint 3 |
| V6 no dead end, V7 one component | "form a loop" | "a single loop" | "a loop" |
| a loop must exist | "form a loop" | "make a loop" | "draw a loop" |

### 5.3 Where they differ from the code

On proper instances with at least two regions I found no difference: all four sources define the same set
of solutions. The differences are confined to degenerate inputs.

1. **A loop is not required by the code.** All three texts ask for a loop. The engine accepts the empty
   answer on a one-region board (section 4). It cannot matter for a board with two or more regions.
2. **"Visited more than once" is a border count in the code.** The texts speak of passing through, or
   entering and leaving, a region. The code counts segments on borders next to the region's cells and allows
   2. The two agree whenever the region has no inner border, hence on every proper instance. The paper
   restricts instances to partitions into polyominoes, which are proper; the inventor's puzzles are proper;
   the engine's editor also allows non-proper instances, where the code is stricter (an inner border crossed
   by the loop costs 2).
3. **Self-crossing.** The inventor's text forbids branching but does not mention crossing; the official text
   and the paper forbid it explicitly; the code has a separate check (V2). I read the inventor's "a single
   loop" as already excluding it.
4. **Words.** The engine and the official text say "country" and "unused" (inherited from the Country Road
   family in the same source file), the inventor says ブロック (block), the paper says "region" and
   "unvisited". They denote the same things.
5. **Numbers.** No source gives the genre numbers; the engine's file format nevertheless has an (empty)
   number block and the editor can store an invisible, unused number (section 4).

Worked examples of the sources under this specification (section 8): the inventor's 4 x 4 example has exactly
one accepted answer, the one he prints; the paper's 5 x 5 example has exactly two, the printed one and one
more, which fits the paper's caption "one of its solutions".

---

## 6. Questions specific to All or Nothing

**How is "visited more than once" computed?** Per region, the engine counts the pairs (cell of the region,
side of that cell) whose border is a region border (`ques === 1`) carrying a segment (`line === 1`). The
region fails when the count is greater than 2 (`country.js:1169-1205`). Nothing else is counted: not visits,
not cells. A separating border counts once for the region on each side; an inner border counts twice for its
region. For a loop on a proper instance the count is twice the number of visits, so the threshold means "at
most one visit".

**When is a region "visited", and when "fully visited"?** For V5 a region is visited (used) when at least
one of its cells has degree > 0, and unused when all have degree 0 (`country.js:1901-1909`). For V4 the code
looks for a region with a cell of degree exactly 2 and a cell of degree exactly 0 (`country.js:1929-1942`).
Once V1, V2, V6 hold, all degrees are 0 or 2 and the two notions fit together: a region is fully visited
(all cells of degree 2), or unused (all cells of degree 0), or it violates V4.

**When are two unused regions "adjacent"?** When there is an inner edge of the grid whose two cells belong
to the two regions (`AreaManager.js:389-416`). That edge is necessarily a region border. Regions that meet
only at a corner are not adjacent, and may both be unused.

**Is an answer with no loop ever accepted?** Yes: the empty answer, on a board with exactly one region
(for example a new board with no borders). No check rejects it: V5 is the only check that can fail on an
empty answer and it needs two adjacent regions. On every board with two or more regions the empty answer
is rejected by V5 (`cbNoLine`). Any non-empty answer that is not a single loop is rejected by V1, V2, V6
or V7.

**Can regions be single cells?** Yes. The engine's test puzzle has two and the inventor's example has three.

**Are there numbers or other clues?** No. The instance is the grid size and the region borders only.

---

## 7. File and URL formats (worked out from the code)

**pzprv3 file** for this genre (`src/pzpr/parser.js:60-69`, `491-529`, `553-582`; `country.js:842-867`;
`src/puzzle/FileData.js:194-214`, `235-308`; `src/variety-common/FileData.js:10-18`, `277-283`, `321-327`,
`410-418`). `/` and newline are the same separator; the test files use `/`. Tokens in a line are separated
by spaces.

```
pzprv3.2          header; ".2" is the file version (the engine always writes 2 for this genre)
nothing           genre id
R                 number of rows       (rows first)
C                 number of columns
block 1   R lines of C-1 tokens     region border between (r,c) and (r,c+1):   1 = border, 0 = none
block 2   R-1 lines of C tokens     region border between (r,c) and (r+1,c):   1 = border, 0 = none
block 3   R lines of C tokens       cell numbers; always "." in this genre
block 4   R lines of C-1 tokens     segment joining (r,c) and (r,c+1):   1 = segment, 0 = none, -1 = cross mark
block 5   R-1 lines of C tokens     segment joining (r,c) and (r+1,c):   same tokens
block 6   R lines of C tokens       cell colour mark: 0 = none, 1 = grey, 2 = yellow
```

Each block is read as a flat list of tokens taken from the stated number of lines and assigned in row-major
order. For file version below 2, block 1 and 2 are replaced by a region-id grid (`decodeAreaRoom`); the
engine never writes that for this genre and no fixture uses it.

**URL** (`src/pzpr/parser.js:265-320`; `country.js:739-773`; `src/variety-common/Encode.js:542-586`):
`nothing/C/R/body`, columns first. `body` is a string of base-32 digits (0-9, a-v), five edges per digit,
most significant bit first: first the R(C-1) borders of block 1 in row-major order, then, starting a new
digit, the C(R-1) borders of block 2. The URL carries the instance only. The test puzzle is
`nothing/5/5/jtbl6r52`.

---

## 8. Validation against the engine's tests

Script: `research/rules/nothing_fixture_check.py` (standard library only; run `python3 -I` on it). It
contains a decoder for the file format, a validator that implements V1 to V7 of this document and nothing
else, and the checks below. It does not execute pzprjs.

Fixtures: `references/pzprjs_excerpts/test_script/nothing.js` (identical to `test/script/nothing.js` of the
clone and to the copy served by puzz.link). All eight boards use the instance `5/5/jtbl6r52`, which has 9
regions, two of them single cells. The accepted board:

```
+---+---+---+---+---+
|   | o---o---o-|-o |
+   + | +---+---+ | +
|   | o | o-|-o-|-o |
+---+-|-+ | +---+---+
| o---o | o---o |   |
+ | +   +---+ | +---+
| o   o-|-o | o-|-o |
+ | + | + | +---+ | +
| o---o | o---o-|-o |
+---+---+---+---+---+
```

| # | Engine expects | Validator, first failing rule | All failing rules | What the board shows |
|---|---|---|---|---|
| 0 | `lnBranch` | V1 `lnBranch` | V1, V5, V6 | three segments meeting at cell (3,0) |
| 1 | `lnCross` | V2 `lnCross` | V2, V5, V6 | four segments meeting at cell (3,1) |
| 2 | `bkLineNe` | V4 `bkLineNe` | V4 | one loop; region {(1,2),(2,2),(2,3),(3,3)} has two cells on it and two off it |
| 3 | `lnPlLoop` | V7 `lnPlLoop` | V7 | two loops, one of them filling the 3 x 2 region without leaving it |
| 4 | `bkPassTwice` | V3 `bkPassTwice` | V3 | one loop; region {(0,1),(0,2),(0,3),(1,1)} has crossing count 4 |
| 5 | `cbNoLine` | V5 `cbNoLine` | V5 | one loop; unused regions {(1,2),(2,2),(2,3),(3,3)} and {(1,3)} share an edge |
| 6 | `lnDeadEnd` | V6 `lnDeadEnd` | V6 | an open path ending at cells (1,3) and (2,3) |
| 7 | null (accepted) | none (accepted) | none | the solution |

**Result: 8 fixtures checked, 8 agree, 0 disagree.** For every rejected fixture the first failing rule in
checklist order has the expected code; the null fixture is accepted.

Further checks made by the same script (they are not engine verdicts):

* Decoding and re-encoding reproduces all 9 engine strings character for character (the 8 boards and the
  expected output of the engine's input test).
* Decoding the URL body `jtbl6r52` with the URL rules of section 7 gives the same borders as the file blocks
  of every fixture. This ties the block order and orientation of the file format to an independent code path.
* The engine's input test draws walls along the two inner vertical grid lines of a 3 x 3 board and marks the
  three columns; the expected file decodes to exactly that (all of block 1 set, block 2 empty, marks 1, 2, 2).
* Exhaustive search over all simple cycles: the test puzzle has exactly 1 accepted answer (fixture 7); the
  inventor's 4 x 4 example (transcribed by hand from the picture in his PDF) has exactly 1, the printed one;
  the paper's 5 x 5 example (TikZ coordinates read from `main.tex`) has exactly 2, including the printed one.
* `--edge-cases` prints what this specification says about 13 small boards that illustrate section 4.

What the fixtures do not cover. No fixture has an empty answer, a one-region board, an inner border, or a
board where the V4 scan order matters. The answers given for those cases rest on the code reading alone.

---

## 9. Not verified, and choices left to the project

1. I did not run the engine. Everything beyond the 8 fixtures (in particular: empty answer accepted on a
   one-region board; inner borders counted twice; the invisible number; the order dependence of the first
   code in 3.5) is derived from the source text of commit 028ca1e.
2. For a formal definition of the decision problem the project must choose between the engine's behaviour
   and the texts on two points where they differ: whether a loop is required (it matters only on one-region
   boards) and whether instances may have inner borders. Restricting to proper instances with at least two
   regions removes both differences; the paper's instances are of that kind.
3. The inventor's sentences were read from an image of the PDF page; the reading matches the two other
   copies cited in section 0. The translation is mine.
4. The live site runs an older build than the clone. The parts relevant here were compared as text and are
   the same, but the engine can change later; this document describes commit 028ca1e.
