# Quick sanity experiment for "{1,4}-in-8 with {0,2}-in-2" graph orientation (= {1,4}-in-8 SAT-E2).
# Instance: n vertices of degree 8 (multigraph, loops allowed); each edge is 'opp' (ordinary edge:
# in at exactly one end) or 'same' (edge through a {0,2}-in-2 vertex: in at both ends or neither).
import random, sys, itertools, collections
def rand_instance(n, p_same, rng):
    half = [v for v in range(n) for _ in range(8)]
    rng.shuffle(half)
    edges = []
    for i in range(0, len(half), 2):
        edges.append((half[i], half[i+1], 'S' if rng.random() < p_same else 'O'))
    return edges
def connected(n, edges):
    adj = collections.defaultdict(set)
    for u, v, _ in edges: adj[u].add(v); adj[v].add(u)
    seen = {0}; st = [0]
    while st:
        x = st.pop()
        for y in adj[x]:
            if y not in seen: seen.add(y); st.append(y)
    return len(seen) == n
def reachable(n, edges):
    states = {tuple([0]*n)}
    for (u, v, t) in edges:
        new = set()
        for s in states:
            if t == 'S':
                new.add(s)
                l = list(s); l[u] += 1; l[v] += 1; new.add(tuple(l))
            else:
                l = list(s); l[u] += 1; new.add(tuple(l))
                l = list(s); l[v] += 1; new.add(tuple(l))
        states = new
    return states
def main():
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    stats = collections.Counter(); examples = {}
    for n in (1, 2, 3, 4, 5):
        trials = {1: 300, 2: 1500, 3: 1500, 4: 600, 5: 120}[n]
        for _ in range(trials):
            edges = rand_instance(n, rng.choice([0.1, 0.3, 0.5, 0.7, 0.9]), rng)
            if not connected(n, edges): continue
            n_opp = sum(1 for e in edges if e[2] == 'O')
            fin = [s for s in reachable(n, edges) if all(d in (1, 4) for d in s)]
            sat = bool(fin)
            minW = min((sum(1 for d in s if d == 1) for s in fin), default=None)
            key = (n, n_opp % 2, sat, minW)
            stats[key] += 1
            if key not in examples: examples[key] = edges
    for k in sorted(stats, key=str): print("n=%d opp_parity=%d sat=%s min#deg1=%s : %d" % (k + (stats[k],)))
    for k, e in examples.items():
        if k[2] is False and k[0] <= 2: print("UNSAT example", k, e)
        if k[3] is not None and k[3] >= 3 and k[0] <= 4: print("needs>=3 deficient", k, e)
main()
