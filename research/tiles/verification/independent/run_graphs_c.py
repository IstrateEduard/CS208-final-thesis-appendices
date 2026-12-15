"""Step 3 for larger graphs, using the C port of the exhaustive solver
(csolve.c; validated to reproduce tiles_indep.solve exactly, including state
counts).  usage: python3 run_graphs_c.py <out> <n> <maxdeg|-> <state_limit> <workers> [only-undone]
"""
import sys, time, multiprocessing as mp
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
from tiles_indep import Inst, replay
from csolve_py import c_solve
from reduction_indep import (build, has_spanning_closed_trail_subsets,
                             spanning_closed_trail_dfs, has_hamiltonian_cycle,
                             even_connected_spanning_subgraphs, euler_circuit,
                             walk_from_trail)

out, N = sys.argv[1], int(sys.argv[2])
maxdeg = None if sys.argv[3] == "-" else int(sys.argv[3])
limit, workers = int(sys.argv[4]), int(sys.argv[5])


def job(gi):
    G = graph_atlas_g()[gi]
    nodes = sorted(G.nodes())
    edges = sorted(tuple(sorted(e)) for e in G.edges())
    md = max(d for _, d in G.degree())
    sct1 = has_spanning_closed_trail_subsets(nodes, edges)
    sct2 = spanning_closed_trail_dfs(nodes, edges) is not None
    hc = has_hamiltonian_cycle(nodes, edges)
    tiles, names = build(nodes, edges)
    I = Inst(tiles)
    t0 = time.time()
    try:
        sol, states = c_solve(I, limit)
        ans = "Y" if sol is not None else "N"
    except RuntimeError as e:
        sol, states, ans = None, limit, "?"
    secs = time.time() - t0
    rep = "ok" if sol is not None else "-"       # c_solve already replayed it with the referee
    okw = totw = 0
    for H in even_connected_spanning_subgraphs(nodes, edges):
        circ = euler_circuit(nodes, list(H))
        for direction in (circ, circ[::-1]):
            for r in range(len(circ)):
                w = walk_from_trail(nodes, names, direction[r:] + direction[:r])
                totw += 1
                okw += 1 if replay(I, w)[0] else 0
    problems = []
    if sct1 != sct2: problems.append("SCT-tests-disagree")
    if ans != "?" and (ans == "Y") != sct1: problems.append("SOLVER!=SCT")
    if okw != totw: problems.append("note-walk-fails")
    if md <= 3 and sct1 != hc: problems.append("SCT!=HC-at-maxdeg3")
    if problems: verdict = "MISMATCH:" + ",".join(problems)
    elif ans == "?": verdict = "UNDECIDED(state-limit)"
    else: verdict = "AGREE"
    return "G%d n=%d m=%d maxdeg=%d %s | %s %s %s | %s C | %s | %d/%d | %d %.2f | %s" % (
        gi, len(nodes), len(edges), md, edges, "Y" if sct1 else "N", "Y" if sct2 else "N",
        "Y" if hc else "N", ans, rep, okw, totw, states, secs, verdict)


if __name__ == "__main__":
    done = set()
    try:
        for line in open(out):
            if line.startswith("G") and "UNDECIDED" not in line:
                done.add(int(line.split()[0][1:]))
    except FileNotFoundError:
        pass
    todo = []
    for gi, G in enumerate(graph_atlas_g()):
        if G.number_of_nodes() != N or not nx.is_connected(G) or gi in done:
            continue
        if maxdeg is not None and max(d for _, d in G.degree()) > maxdeg:
            continue
        todo.append(gi)
    t0 = time.time()
    with open(out, "a") as fh:
        fh.write("# run %s (C port of the solver; 'C' in the plain-solver column) n=%d maxdeg<=%s "
                 "state limit %d, %d graphs to do\n" % (time.strftime("%Y-%m-%d %H:%M:%S"), N, maxdeg, limit, len(todo)))
        with mp.Pool(workers) as pool:
            for line in pool.imap_unordered(job, todo):
                fh.write(line + "\n"); fh.flush()
        fh.write("# done in %.1f s\n" % (time.time() - t0))
    print("done", len(todo), time.time() - t0)
