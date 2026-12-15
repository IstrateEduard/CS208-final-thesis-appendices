# Second sanity run: sparse-cut ("chain-like") instances, looking for satisfiable instances whose
# minimum number of in-degree-1 vertices exceeds 1.
import random, sys, collections
sys.path.insert(0, '.')
def chain_instance(n, rng, p_same):
    # each vertex gets some loops; remaining half-edges are matched to neighbours in a chain/cycle
    for _ in range(1000):
        deg = [0]*n; edges = []
        ok = True
        # links between i and i+1: even small multiplicities
        for i in range(n-1):
            m = rng.choice([1, 2, 2, 3, 4])
            for _ in range(m): edges.append((i, i+1)); deg[i] += 1; deg[i+1] += 1
        if rng.random() < 0.3 and n > 2:
            m = rng.choice([1, 2])
            for _ in range(m): edges.append((0, n-1)); deg[0] += 1; deg[n-1] += 1
        for v in range(n):
            r = 8 - deg[v]
            if r < 0 or r % 2: ok = False; break
            for _ in range(r//2): edges.append((v, v))
        if ok:
            return [(u, v, 'S' if rng.random() < p_same else 'O') for (u, v) in edges]
    return None
def reachable(n, edges):
    states = {tuple([0]*n)}
    for (u, v, t) in edges:
        new = set()
        for s in states:
            if t == 'S':
                new.add(s); l = list(s); l[u] += 1; l[v] += 1; new.add(tuple(l))
            else:
                l = list(s); l[u] += 1; new.add(tuple(l)); l = list(s); l[v] += 1; new.add(tuple(l))
        states = {s for s in new if max(s) <= 4}
    return states
rng = random.Random(int(sys.argv[1]))
stats = collections.Counter(); shown = 0
for n, trials in ((3, 4000), (4, 3000), (5, 1500), (6, 500)):
    for _ in range(trials):
        e = chain_instance(n, rng, rng.choice([0.2, 0.5, 0.8]))
        if e is None: continue
        fin = [s for s in reachable(n, e) if all(d in (1, 4) for d in s)]
        par = sum(1 for x in e if x[2] == 'O') % 2
        minW = min((sum(1 for d in s if d == 1) for s in fin), default=None)
        stats[(n, par, minW)] += 1
        if minW is not None and minW >= 2 and shown < 3:
            shown += 1; print("EXAMPLE needing", minW, "deficient vertices:", e)
for k in sorted(stats, key=str): print("n=%d opp_parity=%d min#deg1=%s : %d" % (k + (stats[k],)))
