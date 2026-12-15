"""T4: random Hamiltonian graphs of maximum degree 3 up to a few hundred vertices.
Graphs: a Hamiltonian cycle on a random vertex order plus a random (perfect or partial) matching
of chords; so the Hamiltonian cycle is known.  Vertex labels are random, so ports are random.
Also: random 3-regular graphs from networkx with a Hamiltonian cycle found by search (n <= 24)."""
import random, sys, time
import networkx as nx
import checks, myref
from checks import check, STATS
rng = random.Random(44)
t0 = time.time()

def cycle_plus_chords(n, frac):
    order = list(range(n)); rng.shuffle(order)
    E = {tuple(sorted((order[t], order[(t + 1) % n]))) for t in range(n)}
    verts = order[:]; rng.shuffle(verts)
    verts = verts[: 2 * int(frac * n / 2)]
    free = set(verts)
    tries = 0
    while len(free) >= 2 and tries < 50 * n:
        tries += 1
        u, w = rng.sample(sorted(free), 2)
        e = tuple(sorted((u, w)))
        if e in E: continue
        E.add(e); free -= {u, w}
    return sorted(E), order

def find_ham(n, edges, limit=2_000_000):
    nb = {v: set() for v in range(n)}
    for u, w in edges: nb[u].add(w); nb[w].add(u)
    cnt = [0]
    def ext(path, seen):
        cnt[0] += 1
        if cnt[0] > limit: raise TimeoutError
        if len(path) == n: return list(path) if path[0] in nb[path[-1]] else None
        for y in nb[path[-1]]:
            if y not in seen:
                seen.add(y); path.append(y)
                r = ext(path, seen)
                if r: return r
                path.pop(); seen.discard(y)
    try: return ext([0], {0})
    except TimeoutError: return "timeout"

rows = 0
for n, reps in [(6, 40), (8, 40), (10, 40), (16, 30), (30, 20), (50, 15), (100, 8), (200, 4), (300, 3), (400, 1)]:
    for r in range(reps):
        frac = rng.choice([1.0, 1.0, 0.5, 0.2, 0.0]) if n % 2 == 0 else rng.choice([0.9, 0.5])
        edges, order = cycle_plus_chords(n, frac)
        if rng.random() < 0.5: order = order[::-1]
        s = rng.randrange(n); order = order[s:] + order[:s]
        check(n, edges, order, rng=rng, n_fleury=(1 if n <= 300 else 0), n_splice=1, n_code=1, light=(n > 100))
        rows += 1
    print(f"cycle+chords n={n:3d}: {reps} graphs, all checks passed (tiles={15*n})  [{time.time()-t0:.0f}s]", flush=True)
for n in (7, 9, 11, 25, 51, 101):
    for r in range(10):
        edges, order = cycle_plus_chords(n, rng.choice([0.9, 0.5, 0.0]))
        check(n, edges, order, rng=rng, n_fleury=1, n_splice=1, n_code=1, light=(n > 60)); rows += 1
    print(f"odd n={n}: 10 graphs passed  [{time.time()-t0:.0f}s]", flush=True)
ham = non = 0
for n in (6, 8, 10, 12, 14, 16, 20, 24):
    for r in range(25):
        g = nx.random_regular_graph(3, n, seed=rng.randrange(10**9))
        edges = sorted(tuple(sorted(e)) for e in g.edges())
        c = find_ham(n, edges)
        if c is None or c == "timeout": non += 1; continue
        ham += 1
        check(n, edges, c, rng=rng, n_fleury=1, n_splice=1, n_code=2)
        check(n, edges, c[::-1], rng=rng, n_fleury=1, n_splice=0, n_code=1)
        s = rng.randrange(n); check(n, edges, c[s:] + c[:s], rng=rng, n_fleury=1, n_splice=0, n_code=1)
print(f"networkx random cubic graphs n=6..24: Hamiltonian cycle found in {ham}, none/timeout in {non}; all found cases passed (forward, reversed, shifted start)  [{time.time()-t0:.0f}s]")
print("totals: instances", STATS["instances"], "random circuits", STATS["circuits"], "code walks", STATS["code_walks"])
print("patterns:", sorted(STATS["patterns"]))
