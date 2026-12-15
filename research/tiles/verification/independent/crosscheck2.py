"""Step 4, extra batches: (a) sparse instances (more unsolvable ones),
(b) the instances I(G) for all connected graphs with 2..4 vertices and the
5-vertex ones with at most 5 edges."""
import os, sys, random, time, collections
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", "..", ".."))
sys.path.insert(0, ROOT)
from tiles.game import Instance, solve as their_solve      # black box
from tiles_indep import Inst, replay, solve, solve_plain
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
from reduction_indep import build

out = sys.argv[1]
rng = random.Random(4242)
N = 3000; dis = 0; ym = yt = 0; badw = 0; lines = []; sh = collections.Counter(); dups = 0
t0 = time.time()
for it in range(N):
    n = rng.randint(3, 7); m = rng.randint(2, 8)
    while True:
        tiles = [set() for _ in range(n)]
        for f in range(m):
            k = rng.choice([2, 2, 2, 2, 4, 4, 6])
            k = min(k, n - (n % 2))
            for i in rng.sample(range(n), k):
                tiles[i].add(f)
        if all(tiles):
            break
        if m < n / 2:      # cannot cover all tiles with 2-tile features: add features
            m += 1
    if rng.random() < 0.25:                         # duplicate pair with private features
        g = m + 100
        tiles[rng.randrange(n)] |= {g}; tiles.append({g})
        if len(tiles) > 7: tiles.pop(); tiles[[i for i,t in enumerate(tiles) if g in t][0]].discard(g)
    tiles = [frozenset(t) for t in tiles if t]
    I = Inst(tiles)
    sh[I.sharing_number()] += 1; dups += len(set(tiles)) < len(tiles)
    mine = solve(I); assert (mine is None) == (solve_plain(I) is None)
    theirs = their_solve(Instance([set(t) for t in tiles]))
    ym += mine is not None; yt += theirs is not None
    if theirs is not None and not replay(I, list(theirs))[0]:
        badw += 1; lines.append("their walk rejected: %r %r" % ([sorted(t) for t in tiles], theirs))
    if (mine is None) != (theirs is None):
        dis += 1; lines.append("YES/NO disagreement: %r mine=%r theirs=%r" % ([sorted(t) for t in tiles], mine, theirs))
with open(out, "a") as fh:
    fh.write("sparse batch: N=%d solvable(mine)=%d solvable(theirs)=%d yes/no disagreements=%d "
             "their walks rejected by my referee=%d secs=%.1f\n  sharing number: %s  with equal tiles: %d\n" % (
                 N, ym, yt, dis, badw, time.time() - t0, sorted(sh.items()), dups))
    for l in lines: fh.write("  " + l + "\n")
    cnt = dis2 = badw2 = 0; t0 = time.time()
    for gi, G in enumerate(graph_atlas_g()):
        n = G.number_of_nodes()
        if n < 2 or n > 5 or not nx.is_connected(G): continue
        if n == 5 and G.number_of_edges() > 5: continue
        nodes = sorted(G.nodes()); edges = sorted(tuple(sorted(e)) for e in G.edges())
        tiles, names = build(nodes, edges); I = Inst(tiles)
        mine = solve(I)
        theirs = their_solve(Instance([set(t) for t in tiles]))
        cnt += 1
        if theirs is not None and not replay(I, list(theirs))[0]: badw2 += 1
        if (mine is None) != (theirs is None):
            dis2 += 1; fh.write("  I(G) disagreement at atlas G%d\n" % gi)
    fh.write("I(G) batch (my builder, both solvers): %d graphs, yes/no disagreements=%d, "
             "their walks rejected by my referee=%d secs=%.1f\n" % (cnt, dis2, badw2, time.time() - t0))
print(open(out).read())
