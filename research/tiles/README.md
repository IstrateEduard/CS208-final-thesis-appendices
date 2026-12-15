# NYT Tiles without teleports: the open problem is NP-complete

Question (Alberti, Chierichetti, Giacchini, Muscillo, Panconesi, Tani, FUN 2026, Conclusions):
what is the complexity of deciding whether a Tiles instance with arbitrary sharing number can
be solved without teleport moves? They prove linear time for sharing number 1.

Answer found on 19 November 2026: **NP-complete, already for sharing number 2.**
So the paper's easy case is the only easy case: sharing number 1 is linear-time, every larger
bound is NP-complete. A polynomial-time algorithm for the general problem exists only if
P = NP.

| Result | Where |
|---|---|
| Theorem 1: NP-complete (sharing number 4, features on 2 or 4 tiles, tiles of 2 or 5 features, no equal tiles). Short proof: 3 tiles per vertex of a graph, solvable iff the graph has a Hamiltonian cycle | `tiles_np_complete.md` |
| Theorem 4: NP-complete for sharing number 2 (15 tiles per vertex) | `tiles_sharing2.md` |
| Theorem 2: linear time if every feature is on exactly two tiles | `tiles_np_complete.md`, Section 4 |
| Proposition 6: features on the same set of tiles can be merged | `tiles_np_complete.md`, Section 4 |
| Theorem 7: linear time if every tile has at most 2 features. Theorem 8: exact formula for the smallest number of teleports when the sharing number is 1 (NP-hard from sharing number 2 on). Written 19 Nov 2026, checked on 20,000 random boards each, **not yet reviewed by anyone** | `tiles_easy_cases.md` |
| Has someone else already solved it? Nothing found on 19 Nov 2026 | `novelty_check.md` |
| Reports of the seven AI reviewers (four on the first note, three on the second) and their own code | `verification/` |

Status: written and checked by AI (Claude), with exhaustive computer checks; **no human expert
has read the proofs yet.**

Code: `tiles/` (see the top-level `README.md` for how to re-run). Outputs: `evidence/tiles/`.
