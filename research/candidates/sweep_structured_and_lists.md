# Sweep: structured solitaire/reconfiguration puzzles and curated open-problem lists

Date: 19 Nov 2026. Scope: (a) solitaire and reconfiguration puzzles with algebraic / matching structure, (b) curated open-problem lists.
About 26 sources opened. Quotes are verbatim from text extracted from the PDF/HTML I downloaded (line breaks removed), unless marked "paraphrase".
"My judgement" sections are mine, not the source's. The two brute-force runs below are quick sanity tests, not proofs; the programs are in the session scratchpad only and are not saved as project evidence.

## Candidates, best first

### 1. Impartial Solitaire Clobber on a full k x n grid: is a position 1-reducible?
- Rules: every cell of a k x n grid holds a black or white stone. A move picks any stone and "clobbers" an orthogonally adjacent stone of the other colour: the clobbered stone is removed and the moving stone takes its place. Question: can the board be reduced to a single stone?
- Source (opened): L. Beaudou, E. Duchene, S. Gravier, "A survey about Solitaire Clobber", Games of No Chance 4, MSRI Publ. 63, 2015. https://library.slmath.org/books/Book63/files/141028-Duchene.pdf
- What the source says:
  - "Indeed, we show that for Impartial Solitaire Clobber, nonmonochromatic positions on grids are 2-reducible. Nevertheless the complexity remains open."
  - "Problem P4 (characterization of the 1-reducible grids). Given a nonmonochromatic position [Phi] of the k x n grid (with k >= n >= 4), is [Phi] 1-reducible?"
  - "Conjecture 16. A position [Phi] on a "large enough" grid G is not 1-reducible if and only if [Phi] is monochromatic or delta(G,[Phi]) = 0 mod [3]." (the PDF text layer renders Phi as "8" and the congruence sign as "≡")
  - delta = number of stones + number of "clashing" stones (stones whose colour differs from the checkerboard colouring); delta mod 3 is invariant under moves (Demaine, Demaine, Fleischer 2004).
  - Known: every nonmonochromatic position with k >= n >= 4 is 2-reducible (Derouet-Jourdan and Gravier 2008, unpublished manuscript, computer-assisted block induction); checkerboard and quasi-monochromatic positions are solved; NP-complete on general graphs and on grid graphs (induced subgraphs of the grid) by reduction from Hamiltonian path.
- My judgement on why polynomial: the conjecture is a closed-form test (count stones and clashing stones mod 3), so proving it gives a linear-time algorithm. The authors themselves say "A careful analysis of the proof in [Derouet-Jourdan and Gravier 2008] may solve Problem P4." The natural proof is an induction over blocks with computer-checked base cases, which suits brute force / SAT.
- My quick brute force (exhaustive over all 2^(kn) full positions, memoised search over all sub-positions): the conjectured rule "1-reducible iff not monochromatic and delta != 0 mod 3" matched on every position for 2x2, 2x3, 2x4, 3x3, 3x4, 3x5, 3x6 and 4x4 (65,536 positions for 4x4; 262,144 for 3x6). It fails only on 2xn boards: 4 exceptions on 2x5, 16 on 2x6, 64 on 2x7, 332 on 2x8, all "predicted yes, actually no". So 2 x n needs separate treatment; the source also singles out 2xn and 3xn as unresolved for 2-reducibility (Problem P3).
- Red flags: hardness on general graphs comes from Hamiltonian path, so the theorem must really use the full rectangle. The 2-reducibility proof it would build on is an unpublished French manuscript, so the base lemmas may have to be redone. Source is from 2015.
- Solved check: OpenAlex lists 6 works citing the survey (2014-2020: correducibility, Cartesian products, circulant graphs, rewrite games, orthogonal colouring); a 2025 follow-up is on correducibility of k-connected graphs. None is about 1-reducibility on grids by title. I could not read the abstracts of the 2014 and 2025 papers.

### 2. Parallel token swapping on a path (fewest rounds)
- Rules: path with n vertices, one distinct token per vertex, target permutation. One round swaps tokens across any set of disjoint edges. Minimise the number of rounds (decision: at most k rounds?).
- Source A (opened): Aichholzer, Demaine, Korman, Lubiw, Lynch, Masarova, Rudoy, Vassilevska Williams, Wein, "Hardness of Token Swapping on Trees", arXiv:2103.06707v2 (ESA 2022), Section 6. https://arxiv.org/abs/2103.06707
  - "For parallel token swapping, even the case of a single long path is open. Kawahara et al. [26] gave an additive approximation algorithm that uses at most one extra round. Is there an optimal algorithm, or is parallel token swapping NP-hard on paths?"
- Source B (opened): Bansal, Gunluk, Shapley, "Parallel Token Swapping for Qubit Routing", arXiv:2411.18581 (PDF dated 14 Aug 2025). https://arxiv.org/abs/2411.18581
  - "Even the basic question "Is the problem NP-Hard on line graphs?" has been open for over three decades."
- Known: NP-hard on trees, even subdivided stars (source A); deciding 2 rounds is polynomial and 3 rounds is NP-complete on general graphs; on paths an odd-even schedule is within one round of optimal (Kawahara, Saitoh, Yoshinaka, arXiv:1612.02948, opened).
- My judgement on why polynomial: the answer is one of two consecutive integers, so the whole problem is "can a non-odd-even schedule save one round?". My quick brute force for n <= 8 (BFS over all permutations; odd-even sort with both starting parities, my own implementation rather than Kawahara's exact algorithm) gave gap 0 for all but 1, 4, 24, 125 permutations at n = 5, 6, 7, 8, and gap never above 1. The exceptions are rare enough to look for a pattern.
- Red flags: open for a long time by source B's account, and the authors of source A explicitly allow that it may be NP-hard. No one has conjectured it is easy. Rare exceptions can equally be the signature of a hard problem.
- Solved check: arXiv listing of "token swapping" papers through Nov 2026 shows approximation results (2411.18581), weighted token swapping (2507.22450), hardness of approximation (2410.19638), nothing settling paths. The 18 works citing source A in OpenAlex (2022-2026) include qubit-routing papers on linear architectures (2023, 2025) but, by title, no exact algorithm or hardness proof for parallel token swapping on paths; source B (2025) is among them and still calls it open.

### 3. Sequential token swapping on a star with two subdivided edges
- Rules: tree = star whose legs are single edges except two legs that are paths; one distinct token per vertex; a move swaps the tokens on the two ends of an edge; minimise the number of swaps.
- Source (opened): arXiv:2103.06707v2, Section 6. "By contrast, there is a polynomial-time algorithm for the case of a broom (a star with only one edge subdivided) [38, 26, 6]. What about a star with two subdivided edges?"
- Known: NP-complete on trees (subdivided star plus one extra leaf per path); polynomial on paths, stars, brooms, complete graphs, complete split graphs.
- My judgement: the closest known case (broom) is polynomial and the hardness construction needs many long legs, which two legs cannot supply. Brute force by BFS over permutations is easy for trees up to about 10 vertices.
- Red flags: this is an optimisation ("shortest sequence") problem, and the known broom algorithm is already intricate. The source asks the question neutrally and does not conjecture an answer.
- Solved check: same arXiv listing as above, nothing on this case found. OpenAlex lists 18 works citing the source (2022-2026); by title none treats this tree class (closest: a 2024 survey on sorting permutations using a transposition tree, not opened).

### 4. Vertex Cover / Independent Set Reconfiguration on outerplanar graphs (even a cycle with a few non-crossing chords)
- Rules: graph G, two vertex covers of size at most k; one step adds or removes one vertex (TAR rule), every intermediate set must be a vertex cover of size at most k. Is the target reachable?
- Source (opened): "CoRe 2019 - Open Problems" (Joffard, Ouvrard, eds.), problem by Amer Mouawad. https://hoanganhduc.github.io/events/CoRe2019/CoRe_2019_Open_Problems.pdf
  - "What is the complexity of this decision problem if G has treewidth at most 2? Or more simply if G is an outerplanar graph: is it polynomial-time solvable, NP-complete or PSPACE-complete? Actually, this is not clear even if G is a cycle with few chords that do not intersect."
- My judgement: polynomial algorithms are known for trees and cactus graphs, so the narrowest version (cycle plus a bounded number of non-crossing chords) is one step beyond a solved case and is easy to brute-force.
- Red flags: it is PSPACE-complete on bounded-bandwidth (hence bounded-treewidth) graphs, so hardness for treewidth 2 is entirely possible; the proposer lists all three outcomes. This is a graph-class problem rather than a puzzle.
- Solved check: weak. Web and arXiv searches found only kernel / structural results on outerplanar graphs (arXiv:2408.04743, 2203.16861), no complexity classification, but I could not confirm it is still open.

### 5. Chip-firing halting problem on Eulerian digraphs / undirected multigraphs with edge multiplicities in binary (long shot)
- Rules: chips on vertices; a vertex with at least as many chips as its out-degree may fire, sending one chip along each out-edge. Does the game terminate?
- Sources (opened): Hujter, Kiss, Tothmeresz, arXiv:1507.03209v4 (Proc. AMS 2017): "Problem 22. Is there a polynomial time algorithm that decides the chip-firing halting problem for Eulerian digraphs (with multiple edges possible)?" and, about the NP ∩ co-NP membership, "which makes it a good candidate for the search of a polynomial algorithm." Tothmeresz, arXiv:2102.11970 (2021): "The chip-firing halting problem is currently known to be in P for Eulerian digraphs in unary encoding, but no polynomial algorithm is known for the O(|V(G)| + log |E(G)|) input size. (Even though the problem is known to be in NP ∩ co-NP.)"
- My judgement: membership in NP ∩ co-NP and an explicit statement by the authors make polynomial the expected answer, but specialists in the area have not found the algorithm, and the difficulty is purely about large numbers. Low feasibility in 2.5 weeks.
- Solved check: the 2021 paper still calls it open; nothing later found (limited search).

## Checked and not recommended
- Rolling cube (die) puzzle on a fully labelled rectangular board (TOPP Problem 68, status "Open", https://topp.openproblem.net/p68). Buchin et al. (CCCG 2007) conjectured a polynomial algorithm for boards with labelled and blocked cells, but M. De Biasi's 2012 preprint "Rolling a Cube can be Tricky" (v0.03, unpublished) proves NP-completeness with blocked cells and shows Hamiltonian cycles are not unique even on fully labelled boards. Only the fully labelled, no-blocked-cells case "remains an open problem". Hamiltonian-cycle structure plus a conjecture that already failed once: low plausibility.
- Solo Chess (2-Solo-Chess): classification completed (arXiv:2603.01675, knights-only and kings-only are NP-complete).
- Ball sort / water sort (arXiv:2202.09495): the open question is how many empty bins guarantee solvability for h = 3, not a complexity question.
- Cyclic shift puzzles (arXiv:2009.10981): open case is NP vs PSPACE for c-coloured token shift.
- 1x1 Rush Hour without fixed blocks: still open per arXiv:2508.19759 (2025), but the authors ask "Is it hard without fixed blocks?"; no sign it is easy.
- Gourds puzzle on boards with holes (arXiv:2409.11723, ISAAC 2024): an open characterisation, only sufficient conditions known; no clean complexity statement.
- Flood-It with 3 colours on 3 x n boards: implied gap in Meeks and Scott (arXiv:1101.5876: NP-hard for k >= 3 and c >= 4), but I did not find an explicit sentence stating it open in the papers I opened.
- Sequential Token Swapping on split graphs, colourful case (arXiv:2210.02835): open, but the authors ask whether it is NP-complete.
- Feedback Vertex Set reconfiguration (token jumping) on graphs of maximum degree 3 (CoRe 2019 list): stated open, not checked further, not puzzle-like.
- Directed token sliding (arXiv:2411.16149), rotation/lune puzzles (CCCG 2025), reconfiguration survey of Bousquet et al. (arXiv:2204.10526, only FPT questions): no suitable open case.

## Coverage gaps
- Not opened: Demaine and Hearn's survey open-problem list, CCCG open-problem columns (other than via TOPP), CoRe lists after 2019, Uehara's 2023 survey (download failed), Hoang's open-problem web page (404), Lights Out and pebbling surveys, peg solitaire on graphs (no complexity statement found by search).
