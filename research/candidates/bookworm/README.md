# Level-k "bookworm" addition puzzles: first check (19 November 2026)

Source: `references/papers/FUN2026.12_bookworm_meta_restoration.pdf` (Chapman et al., FUN 2026).

`bookworm_triage.py` contains three things, all written from the paper's definitions:

* `brute`: evaluates "EXISTS v_k EXISTS! v_(k-1) ... EXISTS! v_1 : the addition is correct"
  directly, by trying all digits;
* `solve_dp`: the candidate polynomial-time algorithm. Level 1 keeps, for each carry (0 or 1),
  the number of ways to fill the level-1 blanks so far, capped at 2. Level j keeps, for each
  state of level j-1, the number of ways to fill the level-j blanks that lead to it, capped
  at 2. The top level asks whether an accepting state can be reached;
* `paper_level2`: the level-2 algorithm as printed in Section 6.2 of the paper (an edge when
  some level-2 filling of the column leaves a unique level-1 filling for the given carries;
  accept if a path exists).

`triage_output.txt` (seed 2026): levels 1, 2, 3 on about 6,000 random instances each and
level 4 on 1,000: `solve_dp` agrees with `brute` on all of them. `paper_level2` is wrong on
271 of the 6,000 level-2 instances, always by answering "yes".
A second run with seed 1 (9,499 instances) gave 0 mismatches as well.

Status: exploratory. No proof written, nothing reviewed.

**Superseded.** This folder is the first exploratory check of 19 November. The worked-out
result is in `research/bookworm/bookworm_in_p.md`, with code in `bookworm/` and outputs in
`evidence/bookworm/`.
