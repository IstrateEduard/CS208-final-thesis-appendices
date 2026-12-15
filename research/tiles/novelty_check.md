# Novelty and reference check for "Teleport-free Tiles is NP-complete"

Date of check: 19 November 2026. Lens: novelty and references only. The proof itself was
NOT verified here (one small independent spot check is reported in Section 5).
Raw API responses: `research/tiles/verification/novelty_raw/`.
Spot-check script: `research/tiles/verification/novelty_spotcheck.py`.

Caveat on method: pages opened with the web-fetch tool are summarised by a small model, so
anything marked (fetch summary) is that tool's reading of the page, not text I read directly.
Items marked (API) are raw JSON/XML I parsed myself.

## 1. Verdict

No evidence was found that the open problem has been resolved elsewhere. Confidence that
the result is new as of today: moderate to high, not certain (limits in Section 4).

Two points a referee would raise:

1. The intermediate problem of Theorem 3 (does G have a spanning closed trail, i.e. is G
   supereulerian) is a classical NP-complete problem: Pulleyblank 1979. The note does not
   cite it. The note's last step ("maximum degree at most 3 ... if and only if G has a
   Hamiltonian cycle") is, according to secondary sources, the same observation Pulleyblank
   used. The Tiles reduction is the new part; the graph-theoretic hardness is not.
2. The note's two references are incomplete (no volume/pages for the FUN paper, no pages or
   DOI for Garey-Johnson-Tarjan). Verified records are in Section 3.

Scope reminder: the note proves hardness. It does not give a polynomial-time algorithm, and
if it is correct there is none unless P = NP. What is polynomial (already in the FUN paper):
solvability with teleports (Theorem 4) and the teleport-free case with sharing number 1
(Theorem 24).

## 2. Has the open problem been resolved? Sources opened

| # | Source | URL | Finding |
|---|---|---|---|
| 1 | arXiv API record (API) | https://export.arxiv.org/api/query?id_list=2509.10846 | One entry, id 2509.10846v1, published and updated 2025-09-13. No later version. |
| 2 | arXiv abstract page (raw HTML parsed) | https://arxiv.org/abs/2509.10846 | Submission history lists only [v1] Sat, 13 Sep 2025 15:05:53 UTC. Abstract: Tiles "solvable with a single, uninterrupted combo requires polynomial time". Nothing on the teleport-free question. |
| 3 | arXiv HTML v1 (fetch summary) | https://arxiv.org/html/2509.10846v1 | Introduction says the general teleport-free complexity "is left as an open problem". No conjecture either way reported. |
| 4 | LIPIcs / DROPS document page (fetch summary) | https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FUN.2026.2 | LIPIcs vol. 366, pp. 2:1-2:23, published 2026-05-15. No erratum or note. No cited-by section. |
| 5 | Local copy of the LIPIcs text (read directly) | references/papers/FUN2026.2_nyt_games.txt, lines 250-252 and 878-881 | Open problem stated in the Introduction and in the Conclusions. The note's quotation matches the Conclusions sentence word for word. |
| 6 | DataCite record of the LIPIcs DOI (API) | https://api.datacite.org/dois/10.4230/LIPIcs.FUN.2026.2 | Title, six authors, LIPIcs vol. 366, number 2, 2:1-2:23, available 2026-05-15, IsVersionOf arXiv:2509.10846. citationCount 0. |
| 7 | DataCite reverse lookup (API) | https://api.datacite.org/dois?query=relatedIdentifiers.relatedIdentifier:"10.4230/LIPIcs.FUN.2026.2" | 1 hit: the complete proceedings volume only. Same query for the arXiv DOI: 0 hits. |
| 8 | Crossref lookup of the LIPIcs DOI (API) | https://api.crossref.org/works/10.4230/LIPIcs.FUN.2026.2 | "Resource not found" (the DOI is registered with DataCite, not Crossref). |
| 9 | OpenAlex work record (API) | https://api.openalex.org/works/https://doi.org/10.4230/LIPIcs.FUN.2026.2 | Work W4415087193, cited_by_count 0, record updated 2026-11-17. |
| 10 | OpenAlex citing works (fetch summary; my direct call was rate-limited) | https://api.openalex.org/works?filter=cites:W4415087193 | meta.count 0. |
| 11 | Semantic Scholar paper + citations (API) | https://api.semanticscholar.org/graph/v1/paper/arXiv:2509.10846/citations | citationCount 1. The one citing paper: F. Carboni, D. Muscillo, "Saving the Queen is hard: Hive is EXPTIME-complete", arXiv:2610.15654 (2026-10-11). |
| 12 | arXiv record of that citing paper (API) | https://export.arxiv.org/api/query?id_list=2610.15654 | Abstract is about Hive and Constraint Logic. Nothing about Tiles. |
| 13 | arXiv metadata searches (API), 15 queries | https://export.arxiv.org/api/query?search_query=... | See list below. No paper other than 2509.10846 concerns NYT Tiles. |
| 14 | FUN 2026 proceedings table of contents (fetch summary, both halves of the page) | https://drops.dagstuhl.de/entities/volume/LIPIcs-volume-366 | Papers 1-40 listed; only paper 2 mentions New York Times / Tiles. Conference 18-22 May 2026, Porquerolles; editor John Iacono. |
| 15 | Hacker News search and thread (API) | https://hn.algolia.com/api/v1/search?query=2509.10846 ; https://hn.algolia.com/api/v1/items/46728063 | Two submissions of the arXiv paper (2025-12-21, 0 comments; 2026-01-23, 33 comments). I scanned all 33 comments for tiles/teleport/sharing/Euler/open problem: two passing mentions of Tiles, no discussion of the open problem. |
| 16 | Stack Exchange API (cstheory, cs, mathoverflow.net, math, puzzling) | https://api.stackexchange.com/2.3/search/advanced?q=Tiles teleport New York Times&site=... | 0 items on every site (also 0 for the excerpt search on cstheory, cs, mathoverflow). |
| 17 | General web search, 6 queries | (search tool) | Only the arXiv / DROPS versions of the original paper and unrelated tiling papers. No Reddit, blog or forum thread on the open problem surfaced. |
| 18 | DBLP search API | https://dblp.org/search/publ/api?q=... | NOT CHECKED: blocked by a bot-protection page (curl and fetch tool). |
| 19 | Google Scholar | https://scholar.google.com/scholar?q=... | NOT CHECKED: redirects to a sign-in/sync URL. |
| 20 | Semantic Scholar keyword search | https://api.semanticscholar.org/graph/v1/paper/search?query=... | NOT CHECKED: HTTP 429 twice. |

arXiv metadata queries run (title/abstract fields; sorted by date; result counts):
`abs:Tiles AND abs:teleport` (2, unrelated); `all:"New York Times" AND all:Tiles` (1, the
paper); `abs:"sharing number"` (6, unrelated); `abs:"New York Times" AND (NP-complete OR
NP-hard OR hardness)` (3: the paper, two Wordle papers from 2022-23); `ti:Tiles AND
(NP-complete OR NP-hard)` (28, tilings and self-assembly, none on this game);
`abs:teleport AND (NP-complete OR NP-hard)` (4, quantum); `"NYT games" OR "New York Times
games"` (1, the paper); `abs:Pips AND NP-*` (4, only the paper relevant); `all:"Letter
Boxed"` (1, the paper); `abs:Strands AND abs:puzzle AND NP-*` (1, the paper); `abs:Tiles
AND abs:combo` (2, only the paper relevant); `abs:NYT AND (puzzle|game) AND (...)` (1, the
paper); `abs:Tiles AND abs:Eulerian` (1, unrelated); `cat:cs.CC AND abs:Tiles`, 13 Sep 2025
to 20 Nov 2026 (5: the paper plus four on polyominoes/tilings/ASP-completeness); `abs:Tiles
AND NP-*`, same dates, all categories (11, none on this game); author searches for Tani,
Giacchini, Muscillo, Alberti, Chierichetti, Panconesi (no later paper on Tiles; Muscillo's
later papers are on Hive and Quoridor-type games).

## 3. Verified bibliographic records

All records below were retrieved in this session. "Crossref" means the Crossref REST API
(https://api.crossref.org/works/<DOI>), fields copied as returned.

### 3.1 The paper that poses the problem

* Alessandro Giovanni Alberti, Flavio Chierichetti, Mirko Giacchini, Daniele Muscillo,
  Alessandro Panconesi, Erasmo Tani. "Man, These New York Times Games Are Hard! A
  Computational Perspective." 13th International Conference on Fun with Algorithms (FUN
  2026), editor John Iacono. LIPIcs, volume 366, pages 2:1-2:23. Schloss Dagstuhl -
  Leibniz-Zentrum fuer Informatik, 2026 (available 2026-05-15). DOI 10.4230/LIPIcs.FUN.2026.2.
  arXiv:2509.10846 (v1 only). Sources: DataCite API, DROPS page, local PDF text.

### 3.2 Hamiltonian cycle in cubic graphs

* M. R. Garey, D. S. Johnson, R. Endre Tarjan. "The Planar Hamiltonian Circuit Problem is
  NP-Complete." SIAM Journal on Computing, volume 5, issue 4, pages 704-714, December 1976.
  DOI 10.1137/0205049. Source: Crossref. Crossref abstract: "We consider the problem of
  determining whether a planar, cubic, triply-connected graph G has a Hamiltonian circuit.
  We show that this problem is NP-complete."
  Assessment: the note's use ("NP-completeness of HAMILTONIAN CYCLE in cubic graphs (Garey,
  Johnson and Tarjan, 1976)") is supported. The note's entry lacks pages and DOI. Since the
  graphs are planar, cubic and 3-connected, hence simple, the hypothesis "simple graph" of
  Theorem 3 is met.
* M. R. Garey, D. S. Johnson, L. Stockmeyer. "Some simplified NP-complete graph problems."
  Theoretical Computer Science, volume 1, issue 3, pages 237-267, February 1976.
  DOI 10.1016/0304-3975(76)90059-1. Source: Crossref (no abstract in the record). A 2026
  preprint (arXiv:2602.15220, fetch summary) attributes Hamiltonian cycle hardness for
  subcubic graphs to this paper. I did NOT verify that attribution against the paper.
* Akiyama, Nishizeki, Saito, "NP-completeness of the Hamiltonian cycle problem for bipartite
  graphs" (J. Inform. Process. 3(2), 1980, 73-76): NOT retrieved from a bibliographic
  database (Crossref has no record). Details are from secondary pages only. Do not cite
  without checking.
* Garey and Johnson, "Computers and Intractability" (1979): no Crossref record for the book
  itself (only reviews). Not retrieved.

### 3.3 Spanning closed trails (supereulerian graphs)

* W. R. Pulleyblank. "A note on graphs spanned by Eulerian graphs." Journal of Graph Theory,
  volume 3, issue 3, pages 309-310, September 1979. DOI 10.1002/jgt.3190030316. Source:
  Crossref. Crossref abstract: "We show that the problem raised by Boesch, Suffel, and
  Tindell of determining whether or not a graph is spanned by an Eulerian subgraph is
  NP-complete. We also note that there does exist a good algorithm for determining if a
  graph is spanned by a subgraph having positive even degree at every node."
  Full text not opened. That the proof goes through Hamiltonian cycles in (sub)cubic graphs
  is reported only by secondary sources (arXiv:2602.15220, fetch summary; web search
  snippets).
* F. T. Boesch, C. Suffel, R. Tindell. "The spanning subgraphs of eulerian graphs." Journal
  of Graph Theory, volume 1, issue 1, pages 79-84, March 1977. DOI 10.1002/jgt.3190010115.
  Source: Crossref.
* Paul A. Catlin. "Supereulerian graphs: A survey." Journal of Graph Theory, volume 16,
  issue 2, pages 177-196, June 1992. DOI 10.1002/jgt.3190160209. Source: Crossref.
* Paul A. Catlin. "A reduction method to find spanning Eulerian subgraphs." Journal of Graph
  Theory, volume 12, issue 1, pages 29-44, March 1988. DOI 10.1002/jgt.3190120105. Source:
  Crossref.

Relevance to the note: Theorem 3 says I(G) is solvable iff G is supereulerian. Combined with
Pulleyblank this gives Theorem 1 directly; the cubic/Hamiltonian step in the note then
serves only to pin down the parameters (tile sizes 2 and 5, sharing number 4). The second
sentence of Pulleyblank's abstract matches the note's Section 6.1 structure (even positive
degrees are easy; connectivity is what makes it hard).

### 3.4 Euler tours in hypergraphs

* Zbigniew Lonc, Pawel Naroski. "On Tours that contain all Edges of a Hypergraph." The
  Electronic Journal of Combinatorics, volume 17, issue 1, article R144, 29 October 2010.
  DOI 10.37236/416. Source: Crossref. Abstract (Crossref): proves "intractability
  (NP-completeness)" of the Euler tour problem in a class of 3-uniform hypergraphs.
* Amin Bahmanian, Mateja Sajna. "Quasi-Eulerian Hypergraphs." The Electronic Journal of
  Combinatorics, volume 24, issue 3, article P3.30, 11 August 2017. DOI 10.37236/6361.
  Source: Crossref.
* M. Amin Bahmanian, Mateja Sajna. "Eulerian properties of hypergraphs." arXiv:1608.01040
  (v1). Source: arXiv API. Abstract: "A flag-traversing tour of a hypergraph corresponds to
  an Euler tour of its incidence graph, hence complete characterization of hypergraphs with
  an Euler tour follows from Euler's Theorem." No journal reference in the arXiv record.
* Zbigniew Lonc, Pawel Naroski. "A linear time algorithm for finding an Euler walk in a
  strongly connected 3-uniform hypergraph." Discrete Mathematics & Theoretical Computer
  Science, vol. 14 no. 1, 5 June 2012. DOI 10.46298/dmtcs.568. Source: Crossref (no page
  field returned).

Relevance: a Tiles instance is a hypergraph (tiles and features; the paper's "structure
graph" is its incidence graph). The paper's Theorem 24 (sharing number 1) is an Euler trail
of the incidence graph, which is the "flag-traversing" notion above. A referee may ask how
teleport-free Tiles with larger sharing number relates to these notions. I found no paper
that states teleport-free Tiles, or an equivalent problem, in hypergraph language.

### 3.5 Eulerian trails with forbidden transitions

* Anton Kotzig. "Moves Without Forbidden Transitions in a Graph." Matematicky casopis,
  volume 18, issue 1, 1968, pages 76-80. No DOI. EuDML doc 33972; DML-CZ handle
  10338.dmlcz/136066. Source: EuDML page (fetch summary). Not in Crossref. MR and Zbl
  numbers on that page were not cross-checked.
* A. Benkouar, Y. Manoussakis, V. Th. Paschos, R. Saad. "Hamiltonian problems in
  edge-colored complete graphs and eulerian cycles in edge-colored graphs : some complexity
  results." RAIRO - Operations Research, volume 30, issue 4, pages 417-438, 1996.
  DOI 10.1051/ro/1996300404171. Source: Crossref. (Conference version: ISA'91 Algorithms,
  LNCS, pages 190-198, 1991, DOI 10.1007/3-540-54945-5_62.) Content not opened.
* Stefan Szeider. "Finding paths in graphs avoiding forbidden transitions." Discrete Applied
  Mathematics, volume 126, issue 2-3, pages 261-273, March 2003.
  DOI 10.1016/s0166-218x(02)00251-2. Source: Crossref. Content not opened.
* Mamadou Moustapha Kante, Christian Laforest, Benjamin Momege. "Trees in Graphs with
  Conflict Edges or Forbidden Transitions." Theory and Applications of Models of Computation
  (TAMC 2013), LNCS, pages 343-354, 2013. DOI 10.1007/978-3-642-38236-9_31. Source: Crossref.
* Herbert Fleischner's monograph: Crossref lists "Eulerian Graphs and Related Topics - Part
  1, Volume 1", Annals of Discrete Mathematics, Elsevier, 1990, DOI
  10.1016/s0167-5060(08)x7030-x, with no author field. Author name is from memory, not from
  the record.

Relevance: weaker than 3.3 and 3.4. The note does not use forbidden transitions; these are
background a referee might mention, not required citations.

## 4. How confident can one be that the result is new?

For:
* arXiv has a single version of the paper; the published LIPIcs version (May 2026) still
  states the problem as open.
* Citation indexes show no follow-up: OpenAlex 0 citing works, DataCite 0, Semantic Scholar
  1 (an unrelated Hive paper by one of the authors).
* arXiv title/abstract searches from September 2025 to today find no other paper on NYT
  Tiles. No discussion on Hacker News or Stack Exchange.
* None of the six authors has posted a later arXiv paper on Tiles.

Could not be checked:
* DBLP, Google Scholar, Semantic Scholar keyword search (all blocked or rate-limited).
* Full-text search. arXiv's API searches metadata only; a paper that solves this inside a
  longer article without "Tiles" in its abstract would be missed.
* Work not on arXiv or not yet indexed: 2026-27 conference submissions, theses, a journal
  version of the FUN paper, talks, private communication with the authors. Citation indexes
  lag by weeks to months.
* Reddit and blogs were covered only through general web search.
* Whether the reduction is "folklore-obvious" to the authors. The paper calls it "a
  challenge to the many fans", and the proof in the note is short, so independent
  concurrent solutions are plausible.

Suggested before any external claim (input to your judgement): ask one of the paper's
authors whether they know of a solution; re-run items 9-13 on the day of posting; cite
Pulleyblank 1979.

## 5. Other observations within this lens

* Quotation check: the block quote in the note matches the paper's Conclusions
  (lines 878-880 of the local text) word for word.
* "The paper proves this is decidable in linear time when the sharing number is 1": matches
  Theorem 24.
* Parameter claims of Theorem 1 for cubic G (features on 2 or 4 tiles, tiles of size 2 or
  5, sharing number 4, no equal tiles) follow from the definitions in Section 5 of the note;
  checked by hand and by the script (K4: sharing number 4).
* Independent spot check (own rules engine, exhaustive search, not importing `tiles/`):
  for P2, triangle, claw, C4, K4, K4 minus an edge, bowtie, K2,3 the instance I(G) is
  solvable without teleports exactly when G has a spanning closed trail (8 of 8 agree).
  This is evidence on 8 tiny graphs only. It is not a verification of Theorem 3.
* Unresolved (not verified by me): correctness of the proofs in Sections 3, 4 and 6 of the
  note; the computer checks listed in its Section 7; the exact content of Pulleyblank's
  proof; the Garey-Johnson-Stockmeyer attribution.
