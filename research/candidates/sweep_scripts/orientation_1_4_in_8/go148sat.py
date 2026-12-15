# Third sanity run with a SAT solver on larger instances (n = 6..14) of the {1,4}-in-8 / {0,2}-in-2
# orientation problem.  Question tested: when the number of ordinary ("opp") edges is odd and the
# instance is satisfiable, is it always satisfiable with exactly ONE vertex of in-degree 1?
import random, sys, collections
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def rand_instance(n, rng, mode):
    if mode == 'config':
        half = [v for v in range(n) for _ in range(8)]; rng.shuffle(half)
        pairs = [(half[i], half[i+1]) for i in range(0, len(half), 2)]
    else:  # 'blobs': groups of 2-3 vertices, dense inside, exactly 2 or 4 edges to the next group / a hub
        pairs = []; deg = [0]*n
        groups = []; i = 0
        while i < n:
            g = list(range(i, min(n, i + rng.choice([1, 2, 3])))); groups.append(g); i = g[-1] + 1
        for a in range(len(groups)):
            b = rng.randrange(a) if (a > 0 and rng.random() < 0.5) else a - 1
            if a == 0: continue
            for _ in range(rng.choice([2, 2, 4])):
                u = rng.choice(groups[a]); v = rng.choice(groups[b])
                pairs.append((u, v)); deg[u] += 1; deg[v] += 1
        for g in groups:
            stubs = [v for v in g for _ in range(8 - deg[v])]
            if any(deg[v] > 8 for v in g) or len(stubs) % 2: return None
            rng.shuffle(stubs)
            pairs += [(stubs[j], stubs[j+1]) for j in range(0, len(stubs), 2)]
    p = rng.choice([0.15, 0.5, 0.85])
    return [(u, v, 'S' if rng.random() < p else 'O') for (u, v) in pairs]

def connected(n, edges):
    adj = collections.defaultdict(set)
    for u, v, _ in edges: adj[u].add(v); adj[v].add(u)
    seen = {0}; st = [0]
    while st:
        x = st.pop()
        for y in adj[x]:
            if y not in seen: seen.add(y); st.append(y)
    return len(seen) == n

def build(n, edges):
    pool = IDPool(); clauses = []
    lits = [[] for _ in range(n)]
    for i, (u, v, t) in enumerate(edges):
        x = pool.id(('x', i))
        a = pool.id(('h', i, 0)); b = pool.id(('h', i, 1))   # fresh copies, so no literal repeats
        clauses += [[-a, x], [a, -x]]
        clauses += ([[-b, x], [b, -x]] if t == 'S' else [[-b, -x], [b, x]])
        lits[u].append(a); lits[v].append(b)
    d = [pool.id(('d', v)) for v in range(n)]
    for v in range(n):
        assert len(lits[v]) == 8
        for bound, sel in ((1, -d[v]), (4, d[v])):
            for enc in (CardEnc.atleast, CardEnc.atmost):
                cnf = enc(lits=lits[v], bound=bound, vpool=pool, encoding=EncType.seqcounter)
                clauses += [c + [sel] for c in cnf.clauses]
    return pool, clauses, d

def solve(clauses, extra):
    with Cadical153(bootstrap_with=clauses + extra) as s:
        return s.solve()

rng = random.Random(int(sys.argv[1])); stats = collections.Counter()
for trial in range(int(sys.argv[2])):
    n = rng.randrange(6, 15); mode = rng.choice(['config', 'blobs', 'blobs'])
    e = rand_instance(n, rng, mode)
    if e is None or not connected(n, e): continue
    par = sum(1 for x in e if x[2] == 'O') % 2
    pool, clauses, d = build(n, e)
    sat = solve(clauses, [])
    if par == 0:
        zero = solve(clauses, [[-x] for x in d])
        stats[(mode, 'even', 'sat' if sat else 'UNSAT', 'all-4 works' if zero else 'ALL-4 FAILS')] += 1
    else:
        am1 = CardEnc.atmost(lits=d, bound=1, vpool=pool, encoding=EncType.seqcounter).clauses
        one = solve(clauses, am1)
        stats[(mode, 'odd', 'sat' if sat else 'unsat', 'one deficient suffices' if one else ('COUNTEREXAMPLE' if sat else '-'))] += 1
        if sat and not one: print("COUNTEREXAMPLE n=%d" % n, e)
for k in sorted(stats): print(k, stats[k])
