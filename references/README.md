# References

**In the public repository, `papers/` and the two `paper_*_source/` folders are left out:** they
hold other people's publications. Download them from the links below. Where a note cites a path
such as `references/papers/...`, it means the local copy of the linked item. `pzprjs_excerpts/`
is included under its MIT licence.

Downloaded 2026-11-18 for study and verification. Originals are the authority; links below.

## papers/
| File | Paper | Link |
|---|---|---|
| 2510.21938.pdf / .txt | Eua-anant, Apinyanon, Jirachaisri, Ruangsuksriwong, Ruangwises. *NP-Completeness Proofs of All or Nothing, Water Walk, and Remembered Length Using the T-Metacell Framework* (v2, 24 Jan 2026) | https://arxiv.org/abs/2510.21938 |
| 2405.08377.pdf / .txt | MIT Hardness Group, Brunner, Chung, Demaine, Diomidova, Hendrickson, Tockman. *ASP-Completeness of Hamiltonicity in Grid Graphs, with Applications to Loop Puzzles* (FUN 2024; arXiv v2) | https://arxiv.org/abs/2405.08377 |
| 2202.02046.pdf / .txt | Tang. *A Framework for Loop and Path Puzzle Satisfiability NP-Hardness Results* (2022) | https://arxiv.org/abs/2202.02046 |
| 2508.11570.pdf / .txt | Kiatchaipipat, Ruangwises. *NP-Completeness Proofs of Puzzles using the T-Metacell Framework* (2025) | https://arxiv.org/abs/2508.11570 |
| 2607.22224.pdf / .txt | Apinyanon. *Ice Walk is ASP-Complete* (July 2026) | https://arxiv.org/abs/2607.22224 |
| FUN2026.2_nyt_games.pdf / .txt | Alberti, Chierichetti, Giacchini, Muscillo, Panconesi, Tani. *Man, These New York Times Games Are Hard! A Computational Perspective* (FUN 2026) | https://doi.org/10.4230/LIPIcs.FUN.2026.2 and https://arxiv.org/abs/2509.10846 |
| FUN2026.12_bookworm_meta_restoration.pdf / .txt | Chapman, Chung, Demaine, Irino, Hendrickson, Kamata, Uehara. *A Bookworm Climbs up the Polynomial Hierarchy* (FUN 2026) | https://doi.org/10.4230/LIPIcs.FUN.2026.12 |
| IPSJ_2024-AL-199-6_Irino_Kamata_Uehara.pdf / .txt | Irino, Kamata, Uehara. IPSJ SIG Technical Report 2024-AL-199(6), in Japanese | https://ipsj.ixsq.nii.ac.jp/records/238533 |
| Irino_2025_JAIST_master_thesis.pdf / .txt | Irino. Master's thesis, JAIST, March 2025, in Japanese | http://hdl.handle.net/10119/19825 |

The .txt files are machine text extractions of the PDFs (figures are lost); use them for searching only.

## paper_2510.21938_source/
The LaTeX source of arXiv:2510.21938v2 (from https://arxiv.org/e-print/2510.21938). All figures are TikZ
drawing code inside main.tex, so the published gadgets can be read off exactly (coordinates, not pixels).

## pzprjs_excerpts/
Files copied from the open-source puzz.link engine, https://github.com/robx/pzprjs
(commit 028ca1e6115fc8009eed67c0dbb6c01f8a56aaad, 15 Nov 2026; licence in LICENSE.txt).
- icewalk.js: rule checks for Water Walk (`waterwalk`)
- country.js: rule checks for All or Nothing (`nothing`) and Remembered Length (`remlen`)
- Answer.js: shared checks (single loop, branch, cross, dead end)
- test_script/*.js: the engine's own test boards with the expected verdict for each
- rules.en.excerpt.yaml: the official English rules text shown on puzz.link
