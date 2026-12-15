"""T3: 'ANY Eulerian circuit of the remaining pairs works' -- many random circuits from my own
generators (random Fleury; random splice), replayed by my referee with deleted == label at every
move, and by tiles.game.simulate.
T5a (negative control): a random Eulerian circuit of the WHOLE planned pair set, without doing the
first lap first.  Not claimed by the note; shows the referees can reject and that the lap matters."""
import random, sys, time
import networkx as nx
import checks, myref
from checks import check, ham_cycles
from tiles import reduction_share2 as R
from tiles.game import simulate
rng = random.Random(33)
t0 = time.time()
plan_cases = [("K3", nx.complete_graph(3), 3000), ("C4", nx.cycle_graph(4), 1500), ("K4", nx.complete_graph(4), 2000),
              ("K4-e", nx.Graph([(0,1),(1,2),(2,3),(3,0),(0,2)]), 1000),
              ("prism", nx.circular_ladder_graph(3), 1500), ("K3,3", nx.complete_bipartite_graph(3, 3), 1500),
              ("cube", nx.cubical_graph(), 600), ("heawood", nx.heawood_graph(), 200)]
tot = 0
for name, g, reps in plan_cases:
    g = nx.convert_node_labels_to_integers(g)
    n = g.number_of_nodes(); edges = sorted(tuple(sorted(e)) for e in g.edges())
    cycs = ham_cycles(n, edges)
    distinct = set(); acc = 0; neg_rej = 0; neg_tot = 0; disagree = 0
    for r in range(reps):
        c = rng.choice(cycs); s = rng.randrange(n); c = c[s:] + c[:s]
        if r < 5:
            T, labels, lap, rest = check(n, edges, c, rng=rng, n_fleury=0, n_splice=0, n_code=0)
            cache = {}
        key = tuple(c)
        if key not in cache:
            T, N, port = myref.build_J(n, edges)
            labels, lap, *_ = myref.plan(n, edges, c, port)
            lp = {frozenset((lap[t], lap[t+1])) for t in range(len(lap)-1)}
            inst, index = R.build(n, edges)
            cache[key] = (T, labels, lap, set(labels) - lp, inst, index)
        T, labels, lap, rest, inst, index = cache[key]
        gen = myref.fleury_random if r % 3 else myref.splice_random
        circ = gen(rest, lap[-1], rng)
        seq = lap + circ[1:]
        ok, msg, deleted = myref.play(T, seq)
        ok2, msg2 = simulate(inst, [index[t] for t in seq])
        if ok != ok2: disagree += 1
        good = ok and all(deleted[k-1] == labels[frozenset((seq[k-1], seq[k]))] for k in range(1, len(seq)))
        if not good:
            print("COUNTEREXAMPLE", name, edges, c, msg); print(seq); sys.exit(1)
        acc += 1
        distinct.add(hash(tuple(seq)))
        # negative control
        if r % 5 == 0:
            whole = myref.fleury_random(set(labels), lap[0], rng)
            okn, msgn, _ = myref.play(T, whole)
            okn2, _m = simulate(inst, [index[t] for t in whole])
            if okn != okn2: disagree += 1
            neg_tot += 1; neg_rej += (not okn)
    tot += acc
    print(f"{name:8s} n={n:2d} remaining pairs={len(rest):4d}  random circuits replayed={acc:5d} distinct={len(distinct):5d} all accepted, deleted==label;"
          f"  control (no lap first): {neg_rej}/{neg_tot} rejected;  referee disagreements={disagree}  [{time.time()-t0:.0f}s]", flush=True)
print("total random circuits accepted:", tot)
