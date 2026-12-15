import random, importlib.util, sys, io, contextlib
spec = importlib.util.spec_from_file_location('nm', sys.argv[1])
buf = io.StringIO()
with contextlib.redirect_stdout(buf):
    nm = importlib.util.module_from_spec(spec); spec.loader.exec_module(nm)
rng = random.Random(77)
bad = wins = 0; T = 1500; nontrivial = 0
for _ in range(T):
    n = rng.randint(5, 9)
    edges = [(rng.randrange(max(0, v - 3), v), v) for v in range(1, n)]
    mult = [rng.choice([1, 1, 1, 2, 2, 3]) for _ in edges]
    deg = [0] * n
    for u, v in edges: deg[u] += 1; deg[v] += 1
    leaves = [v for v in range(n) if deg[v] == 1]
    exits = frozenset(v for v in leaves if rng.random() < 0.6)
    cand = [v for v in range(n) if v not in exits and all(not ((a == v and b in exits) or (b == v and a in exits)) for a, b in edges)]
    if not cand: continue
    s = rng.choice(cand); nontrivial += 1
    b = nm.brute(n, edges, mult, exits, s); f = nm.formula(n, edges, mult, exits, s)
    wins += b; bad += (b != f)
print(f'{nontrivial} random trees (5-9 vertices, start not adjacent to an exit): fugitive wins in {wins}, mismatches = {bad}')
