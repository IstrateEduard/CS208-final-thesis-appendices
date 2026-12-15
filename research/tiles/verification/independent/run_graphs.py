"""Step 3: Theorem 3 of the note on small graphs, with the independent solver.

usage: python3 run_graphs.py <out_file> <min_n> <max_n> [maxdeg] [plain_max_n]
"""
import sys, time
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
from tiles_indep import Inst, replay, solve, solve_plain
from reduction_indep import (build, has_spanning_closed_trail_subsets,
                             spanning_closed_trail_dfs, has_hamiltonian_cycle,
                             even_connected_spanning_subgraphs, euler_circuit,
                             walk_from_trail)

out, lo, hi = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
maxdeg = int(sys.argv[4]) if len(sys.argv) > 4 and sys.argv[4] != "-" else None
plain_max_n = int(sys.argv[5]) if len(sys.argv) > 5 else 4

atlas = graph_atlas_g()
tot = mism = 0
t_start = time.time()
with open(out, "a") as fh:
    fh.write("# run %s  n in [%d,%d] maxdeg<=%s plain-solver for n<=%d\n" % (
        time.strftime("%Y-%m-%d %H:%M:%S"), lo, hi, maxdeg, plain_max_n))
    fh.write("# columns: atlas_index n m maxdeg edges | SCT(subsets) SCT(trail-dfs) HC | "
             "solver(pruned) solver(plain) | solver-walk-replay | note-6.2-walks ok/total | "
             "states secs | verdict\n")
    for gi, G in enumerate(atlas):
        n = G.number_of_nodes()
        if n < lo or n > hi or not nx.is_connected(G):
            continue
        md = max(d for _, d in G.degree())
        if maxdeg is not None and md > maxdeg:
            continue
        nodes = sorted(G.nodes())
        edges = sorted(tuple(sorted(e)) for e in G.edges())
        sct1 = has_spanning_closed_trail_subsets(nodes, edges)
        tr = spanning_closed_trail_dfs(nodes, edges)
        sct2 = tr is not None
        hc = has_hamiltonian_cycle(nodes, edges)
        tiles, names = build(nodes, edges)
        I = Inst(tiles)
        t0 = time.time()
        st = {}
        sol = solve(I, st)
        secs = time.time() - t0
        yes = sol is not None
        if n <= plain_max_n:
            pl = solve_plain(I)
            plain = "Y" if pl is not None else "N"
            if pl is not None:
                assert replay(I, pl)[0]
        else:
            plain = "-"
        rep = "-"
        if yes:
            rep = "ok" if replay(I, sol)[0] else "FAIL"
        # explicit walks of Section 6.2: one Euler circuit per even connected
        # spanning subgraph H, every rotation and both directions
        okw = totw = 0
        for H in even_connected_spanning_subgraphs(nodes, edges):
            circ = euler_circuit(nodes, list(H))
            k = len(circ)
            for direction in (circ, circ[::-1]):
                for r in range(k):
                    trail = direction[r:] + direction[:r]
                    w = walk_from_trail(nodes, names, trail)
                    totw += 1
                    okw += 1 if replay(I, w)[0] else 0
        problems = []
        if sct1 != sct2: problems.append("SCT-tests-disagree")
        if yes != sct1: problems.append("SOLVER!=SCT")
        if plain != "-" and (plain == "Y") != yes: problems.append("plain!=pruned")
        if rep == "FAIL": problems.append("solver-walk-invalid")
        if okw != totw: problems.append("note-walk-fails")
        if md <= 3 and sct1 != hc: problems.append("SCT!=HC-at-maxdeg3")
        verdict = "AGREE" if not problems else "MISMATCH:" + ",".join(problems)
        tot += 1
        mism += 1 if problems else 0
        fh.write("G%d n=%d m=%d maxdeg=%d %s | %s %s %s | %s %s | %s | %d/%d | %d %.2f | %s\n" % (
            gi, n, len(edges), md, edges, "Y" if sct1 else "N", "Y" if sct2 else "N",
            "Y" if hc else "N", "Y" if yes else "N", plain, rep, okw, totw,
            st.get("states", 0), secs, verdict))
        fh.flush()
    fh.write("# done: %d graphs, %d mismatches, %.1f s\n" % (tot, mism, time.time() - t_start))
print(tot, mism, time.time() - t_start)
