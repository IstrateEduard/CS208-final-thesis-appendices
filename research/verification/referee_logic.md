# Referee report (logic lens): "Water Walk is ASP-complete: draft proof" v0.1

Date: 18 November 2026. Reviewed file: `research/waterwalk_asp_proof.md`.

**Verdict: sound with minor fixes.** I could not break the Local Lemma, Claim A or the main
theorem, by hand or by machine. The restricted statement ("every clue is 7, disjoint T-shapes")
is not proved as written, because the escape instance for degenerate graphs lies outside the
restricted class; the repair is one line and I verified it. The instance map W(G) is not a
function as written (unspecified choices). The rest are omissions and wording.

Independence: I did not open `checker/`, `evidence/` or `research/rules/`. Everything below was
re-derived from the draft text, the engine excerpts and the papers. My programs are in
`/private/tmp/claude-501/-Users-eduardistrate-Documents-coding-in-plain-english-final-project/e813d438-7f1d-4298-8c02-81e046176b3d/scratchpad/referee/logic/`
(`ww.py`, `draft_rules.py`, `local_enum.py`, `whole.py`, `whole_random.py`, `whole_multi.py`,
`misc.py`, `smallL.py`, `dist.py`; run with `python3 -I`).

Legend: **[verified]** = I checked it myself and it holds; **[verified wrong]** = I checked it
and it fails; **[not verified]** = I could not check it with the files allowed.

## Summary of issues

| # | Severity | Where | Issue |
|---|----------|-------|-------|
| 1 | minor | Sections 1, 2.3 | The restricted claim is not covered: the fixed unsolvable board (1 x 1, clue 2) has clue 2 and no T-shape, so degenerate source instances are mapped outside the restricted class. |
| 2 | minor | Section 4 | W(G) is not well defined: the orientation of H and the choice at corner vertices are left open. Every corner vertex is ambiguous. |
| 3 | minor | Section 2.1 | The instance definition silently drops two engine features: "?" clues and the `loop_full` variant flag. Neither occurs on W(G), but the draft should say so. |
| 4 | nit | Section 2.3 | Clue 2 on a 1 x 1 board exceeds the engine's `maxnum` (rows x cols = 1). |
| 5 | nit | Section 7 | The small-board evidence barely tests the bijection: of the 206 graphs, 205 have 0 or 1 Hamiltonian cycle and one has 2. |
| 6 | nit | Section 1 | "T-shapes" and "disjoint" are not defined. |
| 7 | nit | Section 5 | Three small steps of the hand proof are used but not stated. |
| 8 | nit | Sections 2.3, 6, References | Theorem numbers are those of the arXiv version; related work (Ice Walk ASP-completeness, arXiv:2607.22224) is not cited. |

## 1. The rules (R1 to R4 against the engine)

What I read: the `waterwalk` entries of the checklist in `icewalk.js` (lines 750-774),
`checkWalkLength` (786-818), `checkNoLineOnNum` (820-824), the `AreaRoomGraph` block (662-681),
the `Cell` posthooks (239-255), `maxnum` (256-258), the encode/decode blocks (682-749), and in
`Answer.js` `checkLineExist`, `checkLineCount`, `checkOneLineBase`, `checkNoLineIfVariant`.

Checklist entries that apply to `waterwalk`, in order: `checkLineExist`, `checkBranchLine`,
`checkCrossLine`, `checkWaterWalk`, `checkLessWalk`, `checkOverWalk`, `checkOneLoop`,
`checkNoLineOnNum`, `checkNoLineIfVariant`, `checkDeadendLine`. `waterwalk` does not set
`isLineCross` (only `icewalk`, `circuitwalk`, `firewalk` do), so crossings are forbidden.

A "room" is a connected component of cells joined by a drawn segment whose two cells are of the
same kind (`isedgevalidbylinkobj`: `border.isLine()` and equal `ice()`). On a non-branching loop
this is a maximal run of consecutive same-kind cells along the loop, which is the draft's
"ground stretch"; it is not a geometric row. `checkWaterWalk` fails when a water cell's room has
more than 2 cells; `checkLessWalk` / `checkOverWalk` compare a positive clue with its room size.

What I did:
- Wrote my own engine-faithful checker (`ww.py`) from those functions and ran it on the 10 boards
  in `test_script/waterwalk.js`: first fail code equals the engine's expected code on 10 of 10
  (including the one accepted board). **[verified]**
- Wrote a literal implementation of R1-R4 that walks along the loop (`draft_rules.py`) and
  compared it with the engine-faithful checker on every segment set of 400 random boards of sizes
  2x2 to 3x4 with positive clues on ground cells: 10,820,480 segment sets, 274 accepted,
  0 disagreements. This includes all-ground loops (the room is the whole loop, so the clue must
  equal the loop length) and all-water loops (rejected by both). **[verified]**

Findings:
- R1-R4 agree with the engine on boards whose clues are positive integers on ground cells and
  whose variant flag is off. **[verified]**
- Issue 3 (minor). The draft's instance definition omits two things the engine has:
  (a) "?" clues: file token `-` gives `qnum = -2` (line 709-710). `checkNoLineOnNum` tests
  `qnum !== -1`, so a "?" cell must be on the loop, while `checkWalkLength` skips `qnum <= 0`, so
  it has no length condition. (b) the variant flag `f` / config `loop_full` (lines 686, 696, 771,
  and `checkNoLineIfVariant` in `Answer.js`): when set, every cell must be on the loop. With that
  flag set, no W(G) has a solution, since f(C) leaves cells unvisited. Neither feature appears on
  W(G), so the hardness proof is unaffected, and membership in FNP holds with or without them.
  The draft should state that the theorem is for the standard rules with the flag off.
- A clue on a water cell cannot be produced by the editor or the file format: setting a number
  on a water cell turns it into ground and setting water clears the number (posthooks, lines
  240-252), and the file tokens `#` and a number are mutually exclusive. Whether a hand-made URL
  can produce one depends on `decodeIce` / `decodeNumber16`, which are not in the excerpts.
  **[not verified]** It does not arise on W(G).
- Reading note for R3: "in a row" must be read as "consecutive along the loop", including around
  bends. The draft's N4 uses it that way, which matches the engine.

## 2. The source problem

- Theorem 4.9 of arXiv:2405.08377 reads: "Finding Hamiltonian cycles on an undirected
  max-degree-3 spanning subgraph of a rectangular grid graph is ASP-complete, even when every
  degree-3 vertex has a forced side edge." The draft quotes the first half; that is a correct,
  weaker statement. Definitions 4.2-4.4 match the draft's Section 2.3. **[verified]**
- Mapping the instances with a vertex of degree 0 or 1 to a fixed unsolvable board is legitimate:
  the instance map stays polynomial and the bijection between two empty sets is trivial. The case
  r = 1 or c = 1 is covered because an end vertex of a 1 x c grid has degree at most 1; the draft
  should say this in one sentence, since "source graph" requires r, c >= 2. **[verified]**
- The 1 x 1 board with clue 2 has no segment at all, so the engine reports `brNoLine` (and
  `lnIsolate`); it is unsolvable. **[verified]**
- Issue 4 (nit). `Cell.maxnum` is `cols * rows` (lines 256-258), which is 1 on a 1 x 1 board, so
  clue 2 is outside the range the editor accepts. Whether the URL decoder accepts it is
  **[not verified]**. See Issue 1 for a replacement that removes the question.

## 3. Claim A (choice of closed sides)

Checked by hand for every kind of vertex (q = number of grid neighbours):
- interior, degree 3 (q = 4): one side without a G-edge, it is an H-edge; closed.
- interior, degree 2: two H-edges at v; H has maximum degree 2, so in a consistent orientation
  one is incoming and one outgoing; the incoming one is closed, the spare arm faces the outgoing
  one, whose other end closes it.
- side of the rectangle, degree 3 (q = 3): the only side without a G-edge faces outside; closed.
- side, degree 2: one outside side and one H-edge. If the H-edge is incoming it is closed and the
  spare arm faces the board edge; if it is outgoing the outside side is closed.
- corner (q = 2): degree is 2, both non-G sides face outside, no H-edge.
The proof of Claim A (uv not in G is some vertex's incoming H-edge, and an incoming H-edge is
always closed) is correct in all cases. **[verified]**

Machine check: my own implementation of the rule (`closed_sides` in `whole.py`) asserts Claim A
on every graph it handles: all 206 source graphs on 2x2, 2x3, 2x4, 3x3, 2x5, 2x6, 3x4, then 405
boards with random orientations and random corner choices, then 508 random graphs on grids from 3x5 to 6x6.
No failure. **[verified]**

- Issue 2 (minor). The rule is not a function. "Orient each path and each cycle consistently"
  leaves 2 choices per component of H, and "close a side that faces the outside" leaves 2 choices
  at every corner vertex, because a corner always has two outside-facing sides and no H-edge.
  Smallest example: the 2 x 2 source graph (the 4-cycle), where H is empty and the text allows
  2^4 = 16 different boards. Every choice gives a correct board (tested: 405 boards with random
  choices, solution set equal to the image of the Hamiltonian cycles every time), but "the
  instance W(G)" and "computable in polynomial time" need one fixed choice.
- I found no source graph on which the rule is undefined or wrong.

## 4. The Local Lemma

### Machine check (independent method)
`local_enum.py` enumerates all segment sets satisfying N1-N5 with a SAT solver (N1, N3, N4 as
clauses; N2 and N5 as lazily added no-goods; each model blocked exactly). Outside cells are
present on all four sides and count as water, which is the most permissive setting.

| L | closed side | pictures | per pair of exits | equal to the three straight paths |
|---|-------------|----------|-------------------|-----------------------------------|
| 1 | each of N, E, S, W | 7 | 2, 2, 3 | no |
| 2 | each | 11 | 3, 3, 5 | no |
| 3 | each | 3 | 1, 1, 1 | yes |
| 4 | each | 3 | 1, 1, 1 | yes |
| 5 | each | 3 | 1, 1, 1 | yes |

This agrees with the draft's table for L = 1 to 4. **[verified]**

### Hand proof, L = 3, explicit coordinates
Tile T(3, W), rows and columns 0-8, centre (4,4), arms N (3,4),(2,4),(1,4); E (4,5),(4,6),(4,7);
S (5,4),(6,4),(7,4); exits (0,4), (4,8), (8,4). The closed side W is perpendicular to arms N and
S and opposite to arm E, so this one tile covers both situations asked for.

- N1-N5 from R1-R4, E1, E2: N1 and N3 are immediate. N2: a closed loop inside the picture would
  be all of S, contradicting E2. N4: a water cell with two water loop neighbours is three water
  cells in a row; outside cells are water by E1. N5: ring cells are water, so the stretch through
  the centre stays in the tile. All correct. **[verified]**
- Step 1. Ring cells with a ground neighbour: computed for L = 3..6 and all closed sides, they
  are exactly the exit cells. A corner has only ring and outside neighbours. Correct.
- Step 2. The ground cells form a spider with three legs of 3; a path through the centre has
  7 cells only if it is two full legs. Correct.
- Step 3, arm N, west side (the east side and the other arms are listed in `misc.py` output and
  are the same up to symmetry):
  - q = (0,3): neighbours (-1,3) outside, (0,2) ring, (0,4) exit, (1,3) water. No ground.
  - b = (1,3): neighbours (0,3) ring, (1,2) water, (2,3) water, (1,4) the tip.
  - b2 = (1,2): neighbours (0,2) ring, (1,1), (2,2), (1,3), all water. No ground.
  - d = (2,3): neighbours (1,3), (2,2), (3,3) water and (2,4), the arm cell at distance 2, which
    already has its two loop neighbours (1,4) and (3,4).
  - Arm E (opposite the closed side), north side: q = (3,8), b = (3,7), b2 = (2,7), d = (3,6);
    the only ground neighbours are the tip (4,7) for b and (4,6) for d.
  The 6 (arm, side) cases of T(3, W) were listed by program and read one by one; the other three
  closed sides, and L = 4, 5, 6, were checked by the same program without listing. The facts
  about d fail for L = 1, 2, as the draft says. **[verified]**
- Step 4. Correct. A second path would need two crossings at exit cells not used by P(s,t), and
  only one exit cell is left.

### Pictures the argument might forget (what I tried)
- A path that touches the tile without the centre: it needs two crossings (N2), both at exit
  cells (Step 1), each followed by a tip; excluded by Step 4. Not found by the enumeration.
- A path through ring cells with no crossing: it would be a closed loop (N2).
- Two paths in one picture: Step 4. Not found by the enumeration.
- A crossing through a corner ring cell: both possible continuations are water; N4.
- A segment along the boundary, between two ring cells of the same tile: each of the two cells
  would need a ground neighbour on its other side, so both would be exit cells, and two exit
  cells are never adjacent. Between ring cells of two different tiles: that is a crossing, so
  both must be exit cells (Step 1 applied to each tile).
- A tile at the board edge: fewer crossings exist, which only removes pictures.
- A board consisting of one tile (E2 fails): 0 solutions for each closed side. **[verified]**
I found no counterexample.

- Issue 7 (nit). Three facts are used silently and should be written down: (i) in Step 2, the
  three neighbours of a tip other than its arm neighbour are all water, which is why the stretch
  ends there; (ii) in Step 4, an exit cell has exactly one outside neighbour because it is not a
  corner, which is why it carries at most one crossing; (iii) Steps 1 and 3 also cover an exit
  cell on the board edge, where no crossing exists and the loop therefore cannot use that arm.

## 5. The theorem

- f(C) is a solution: I built f(C) from the draft's description for every Hamiltonian cycle of
  every tested graph and ran the engine-faithful checker on the whole board; always accepted.
  This includes tiles whose spare arm faces the board edge and tiles whose spare arm faces a
  closed side. **[verified]**
- g(S) is a Hamiltonian cycle and f, g are inverse: I enumerated ALL solutions of W(G) with a SAT
  solver (single-loop and R4 conditions added lazily; every solution re-checked by both
  checkers) and compared the set with { f(C) }:

| Test | Boards | Result |
|------|--------|--------|
| all source graphs on 2x2, 2x3, 2x4, 3x3, 2x5, 2x6, 3x4 | 206 graphs (1, 2, 7, 10, 22, 71, 93), 67 cycles (1, 2, 4, 0, 8, 16, 36) | solution set = f(cycles) for all 206 |
| the same graphs up to 3x4 without 2x6, random orientation and corner choices, 3 per graph | 405 | equal for all |
| random source graphs 4x4, 3x5, 4x5, random choices | 330 (44 with a cycle) | equal for all |
| dense random source graphs 4x4, 4x5, 4x6, 6x4, 5x6, 6x6, random choices | 178 (cycles per graph: 0: 71, 1: 32, 2: 55, 3: 13, 4: 4, 5: 2, 6: 1) | equal for all |
| 2x2 and 2x3 with L = 1, 2 | 6 | 16 and 81 solutions (2x2); 144 and 2025 (2x3, both graphs), the two numbers the draft states |

  The graph and cycle counts 206 and 67 of the draft's Section 7 are reproduced. **[verified]**
- Polynomial time and FNP membership: correct. A solution has at most 2 x (number of cells)
  segments and the checks are linear.
- Corollary 5.1: the tile meets the framework's requirements (three exits, any pair usable,
  the four rotations are the four closed sides and the tile is mirror symmetric, the clue forces
  a visit, a crossing needs an exit on both sides, one local solution per pair of exits). The
  draft's direct proof from Theorem 4.9 is more careful than the framework paper's own one-line
  proof of Corollary 5.1, since it also treats spare arms that face the board edge. **[verified]**
- Issue 5 (nit). In the draft's 206-graph evidence, the number of Hamiltonian cycles per graph is
  0 or 1 for 205 graphs and 2 for one graph (3x4). So that table mainly shows "no spurious
  solution" and "at least the right one"; it hardly exercises a bijection between sets of size
  above 1. My dense test (75 boards with 2 to 6 cycles) fills this gap and found no mismatch; the
  draft should add such graphs to its own evidence.

## 6. Consequences and the restricted version

- "Another solution is NP-complete" and "counting is #P-complete" follow from ASP-completeness
  because ASP reductions are parsimonious; the framework paper states the same consequences with
  the same attribution to Yato and Seta. Fine.
- Issue 1 (minor). The second sentence of the theorem is not proved as written. Instances with a
  vertex of degree 0 or 1 are sent to a 1 x 1 board with clue 2, which has a clue different
  from 7 and no T-shape. A reduction to the restricted problem must land in the restricted class
  for every source instance. Repair, verified: send those instances to the 9 x 9 board that
  consists of the single tile T(3, W). It has one clue 7, its ground is one T-shape, and it has
  0 solutions (checked for all four closed sides). This also removes Issue 4.
- Issue 6 (nit). Define the shape: a centre cell with three straight arms of 3 cells (10 cells),
  clue 7 on the centre, any two shapes separated by at least 2 water cells. "Disjoint" alone
  would allow adjacent shapes, which the proof does not cover.

## 7. Other points a hostile referee would raise

- Issue 8 (nit), citations. (a) "Theorem 4.9" and "Corollary 5.1" are the numbers of the arXiv
  version; arXiv:2607.22224 cites the same source result as "Theorem 17" of the LIPIcs version.
  Say which version is meant. I did not see the LIPIcs version. **[not verified]**
  (b) arXiv:2607.22224 ("Ice Walk is ASP-Complete", July 2026, by a co-author of the paper being
  strengthened) proves the sibling result from the same source problem and is not cited. Its text
  does not mention Water Walk. **[verified]** It should be cited as related work, and it raises
  the priority risk that Section 8 of the draft already admits is open.
- The quotations from arXiv:2510.21938 are exact, and its Figure 8 (TikZ source) is a 5 x 5 tile
  with clue 3 and three arms of one cell, i.e. T(1, W). **[verified]**
- The theorem is about the rules as implemented on puzz.link; Section 8 says the inventor's
  statement was not compared. That caveat belongs next to the theorem, not only at the end.
- Section 7, row 3 cites "the AI-use log" as the source of a number; a referee will ask for a
  file that can be re-run.
- I found no overclaim in the main statement. Minimality of the 9 x 9 tile is correctly listed as
  unknown; my enumeration confirms only that L = 1 and L = 2 of this family fail.

## What I could not check

- The draft's own programs and evidence files (excluded by the ground rules), including the
  description of how `waterwalk_local.py` prunes and the claim that the two computations are
  independent of each other.
- Engine code outside the excerpts: the base `AreaRoomGraph` (which cells are nodes), `decodeIce`,
  `decodeNumber16`, and whether a URL can carry a clue above `maxnum` or a clue on water. The 10
  engine test boards are consistent with my reading of the room construction.
- The LIPIcs version of the framework paper and the Yato-Seta paper (not in the folder).
- The inventor's original rules text.
