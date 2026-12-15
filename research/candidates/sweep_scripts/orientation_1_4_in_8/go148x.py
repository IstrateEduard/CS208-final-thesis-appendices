# Cross-check: SAT encoding (go148sat.build) against exhaustive DP on small instances.
import random, sys, types
src = open('go148sat.py').read().split("rng = random.Random(int(sys.argv[1])); stats")[0]
m = types.ModuleType('g'); exec(src, m.__dict__)
def dp(n, edges):
    states = {tuple([0]*n)}
    for (u, v, t) in edges:
        new = set()
        for s in states:
            if t == 'S':
                new.add(s); l = list(s); l[u] += 1; l[v] += 1; new.add(tuple(l))
            else:
                l = list(s); l[u] += 1; new.add(tuple(l)); l = list(s); l[v] += 1; new.add(tuple(l))
        states = new
    fin = [s for s in states if all(d in (1, 4) for d in s)]
    return bool(fin), (min(sum(1 for d in s if d == 1) for s in fin) if fin else None)
rng = random.Random(5); bad = 0; tot = 0; unsat = 0
for _ in range(1500):
    n = rng.randrange(1, 5)
    e = m.rand_instance(n, rng, 'config')
    sat_dp, minw = dp(n, e)
    pool, clauses, d = m.build(n, e)
    sat_s = m.solve(clauses, [])
    one = m.solve(clauses, m.CardEnc.atmost(lits=d, bound=1, vpool=pool, encoding=m.EncType.seqcounter).clauses)
    tot += 1; unsat += (not sat_dp)
    if sat_s != sat_dp or one != (sat_dp and minw <= 1): bad += 1
print("instances", tot, "unsat", unsat, "disagreements", bad)
