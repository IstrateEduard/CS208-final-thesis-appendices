# Structured family check with the SAT encoding from go148sat.py (cross-checked against exhaustive DP):
# hubs whose half-edges go to pendant vertices (pendant = 3 loops + 2 edges to its hub).
# Looks for satisfiable instances in which every solution has >= 3 vertices of in-degree 1.
import itertools, collections, sys, types
src = open('go148sat.py').read().split("rng = random.Random(int(sys.argv[1])); stats")[0]
m = types.ModuleType('g'); exec(src, m.__dict__)
def classify(n, edges):
    pool, clauses, d = m.build(n, edges)
    if not m.solve(clauses, []): return 'unsat'
    for b in (0, 1, 2):
        am = m.CardEnc.atmost(lits=d, bound=b, vpool=pool, encoding=m.EncType.seqcounter).clauses
        if m.solve(clauses, am): return 'min=%d' % b
    return 'min>=3'
pend_types = [(k, ext) for k in range(4) for ext in ('SS', 'SO', 'OO')]
def pendant_edges(p, hub, typ):
    k, ext = typ
    return [(p, p, 'O')]*k + [(p, p, 'S')]*(3-k) + [(p, hub, ext[0]), (p, hub, ext[1])]
stats = collections.Counter(); ex = []
for combo in itertools.combinations_with_replacement(pend_types, 4):
    edges = []
    for i, typ in enumerate(combo): edges += pendant_edges(i+1, 0, typ)
    r = classify(5, edges); stats[('1hub', r)] += 1
    if r == 'min>=3': ex.append(('1hub', combo))
sub = [pend_types[i] for i in (0, 2, 3, 5, 6, 8, 9, 11)]
for link in ('SS', 'SO', 'OO'):
    for c1 in itertools.combinations_with_replacement(sub, 3):
        for c2 in itertools.combinations_with_replacement(sub, 3):
            if c2 < c1: continue
            edges = [(0, 1, link[0]), (0, 1, link[1])]
            for i, typ in enumerate(c1): edges += pendant_edges(2+i, 0, typ)
            for i, typ in enumerate(c2): edges += pendant_edges(5+i, 1, typ)
            r = classify(8, edges); stats[('2hub', r)] += 1
            if r == 'min>=3': ex.append(('2hub', link, c1, c2))
for k in sorted(stats): print(k, stats[k])
print("instances needing >=3 deficient vertices:", len(ex)); print(ex[:3])
