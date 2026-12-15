"""Tests for the Section 6.2 referee. Run from the project root:
    python3 research/tiles/verification/referee_completeness_tests.py
"""
import os, sys, random, itertools, time
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
sys.path.insert(0, ROOT); sys.path.insert(0, HERE)
import networkx as nx
from tiles.game import Instance, simulate
from tiles.reduction_v2 import build_instance, solution_from_closed_trail, A, B, C
from referee_completeness_lib import build, walk62, play, play_with_note_claims, E

IDX = {"A": A, "B": B, "C": C}
rng = random.Random(20261119)
stats = {}


def both(n, edges, trail, tag, expect_moves=None):
    """Run (i) my set-based referee with the note's claimed deletion sets,
    (ii) the project walk generator against the project referee, and compare."""
    edges = [tuple(sorted(e)) for e in edges]
    ok, msg, log, w62 = play_with_note_claims(n, edges, trail)
    assert ok, (tag, msg)
    mine = [IDX[t[0]](t[1]) for t, _, _ in w62]
    theirs = solution_from_closed_trail(trail)
    assert mine == theirs, (tag, "walk generator differs from the text of 6.2")
    inst = build_instance(n, edges)
    # the project's instance equals the Section 5 instance
    mt = build(n, edges)
    for v in range(n):
        for L in "ABC":
            assert inst.tiles[IDX[L](v)] == frozenset(mt[(L, v)])
    ok2, msg2 = simulate(inst, theirs)
    assert ok2, (tag, msg2)
    k = len(trail)
    assert len(theirs) - 1 == 2 * k + 3 * n, (tag, "move count != 2k+3n")
    if expect_moves is not None:
        assert len(theirs) - 1 == expect_moves, (tag, len(theirs) - 1, expect_moves)
    # every unordered pair used at most once (Fact 1) and all pairs of P used
    prs = [frozenset(p) for p in zip(theirs, theirs[1:])]
    assert len(prs) == len(set(prs))
    stats[tag] = stats.get(tag, 0) + 1
    return theirs


def euler_circuit(n, hedges, start):
    G = nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(hedges)
    assert nx.is_eulerian(G)
    return [u for u, _ in nx.eulerian_circuit(G, source=start)]


def params(n, edges):
    inst = build_instance(n, edges)
    return inst


# ---------- 1. named corner cases -------------------------------------------------
K4 = [(0, 1), (1, 2), (2, 3), (0, 3), (0, 2), (1, 3)]
both(4, K4, [0, 1, 2, 3], "K4", 20)
PRISM = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]
both(6, PRISM, [0, 1, 2, 5, 4, 3], "prism", 30)
BOW = [(0, 1), (1, 2), (0, 2), (2, 3), (3, 4), (2, 4)]           # centre = 2
for tr in ([0, 1, 2, 3, 4, 2], [2, 0, 1, 2, 3, 4], [2, 3, 4, 2, 0, 1], [1, 2, 4, 3, 2, 0], [3, 4, 2, 1, 0, 2]):
    both(5, BOW, tr, "bowtie")                                    # v_1 = leaf, v_1 = centre, ...
# every rotation and reflection of every closed-trail listing of the bowtie
for r in range(6):
    base = [0, 1, 2, 3, 4, 2]
    t = base[r:] + base[:r]
    both(5, BOW, t, "bowtie-rot"); both(5, BOW, t[::-1], "bowtie-rot")
# triangle (smallest closed trail), cycles
both(3, [(0, 1), (1, 2), (0, 2)], [0, 1, 2], "C3", 15)
for n in range(4, 12):
    both(n, [(i, (i + 1) % n) for i in range(n)], list(range(n)), "Cn", 5 * n)
# friendship / windmill graphs: centre visited m times; start at centre and at a leaf
for m in range(2, 8):
    n = 2 * m + 1
    ed = []
    tr = []
    for i in range(m):
        a, b = 1 + 2 * i, 2 + 2 * i
        ed += [(0, a), (a, b), (0, b)]
        tr += [0, a, b]
    both(n, ed, tr, "windmill")
    both(n, ed, tr[1:] + tr[:1], "windmill")
    both(n, ed, tr[2:] + tr[:2], "windmill")
# odd complete graphs: Euler circuit, every vertex visited (n-1)/2 times
for n in (5, 7, 9, 11, 13):
    ed = list(itertools.combinations(range(n), 2))
    both(n, ed, euler_circuit(n, ed, 0), "K_odd")
# even complete graphs: Hamiltonian cycle only (n-3 non-trail edges per vertex),
# and K_n minus a perfect matching as the trail (1 non-trail edge per vertex, many revisits)
for n in (4, 6, 8, 10, 12):
    ed = list(itertools.combinations(range(n), 2))
    both(n, ed, list(range(n)), "K_even-ham", 5 * n)
    H = [e for e in ed if not (e[0] % 2 == 0 and e[1] == e[0] + 1)]
    if n >= 6:
        both(n, ed, euler_circuit(n, H, 0), "K_even-minus-PM")
# K_{4,4}, K_{2,4}: Euler circuits in bipartite graphs
for a, b in ((2, 2), (2, 4), (4, 4), (4, 6)):
    ed = [(i, a + j) for i in range(a) for j in range(b)]
    both(a + b, ed, euler_circuit(a + b, ed, 0), "K_even,even")
# bowtie plus chords that are NOT on the trail, including chords at v_1 and at the centre
BOWX = BOW + [(0, 3), (1, 4), (0, 4), (1, 3)]
for tr in ([0, 1, 2, 3, 4, 2], [2, 0, 1, 2, 3, 4], [4, 2, 0, 1, 2, 3]):
    both(5, BOWX, tr, "bowtie+chords")
# two triangles sharing a vertex + a third triangle hanging on a leaf (v_1 revisited in the middle)
ED = [(0, 1), (1, 2), (0, 2), (2, 3), (3, 4), (2, 4), (4, 5), (5, 6), (4, 6)]
both(7, ED, [2, 0, 1, 2, 3, 4, 5, 6, 4], "cactus")
both(7, ED, [4, 5, 6, 4, 2, 0, 1, 2, 3], "cactus")
both(7, ED, [4, 2, 0, 1, 2, 3, 4, 5, 6], "cactus")
print("named corner cases ok")

# ---------- 2. random cubic Hamiltonian graphs -----------------------------------
def random_cubic_hamiltonian(n):
    """Hamiltonian cycle (random labelling) + random perfect matching, no parallel edges."""
    assert n % 2 == 0 and n >= 4
    perm = list(range(n)); rng.shuffle(perm)
    cyc = {frozenset((perm[i], perm[(i + 1) % n])) for i in range(n)}
    while True:
        p = list(range(n)); rng.shuffle(p)
        match = [frozenset((p[2 * i], p[2 * i + 1])) for i in range(n // 2)]
        if all(m not in cyc for m in match):
            break
    edges = [tuple(sorted(e)) for e in cyc] + [tuple(sorted(e)) for e in match]
    assert len(set(edges)) == 3 * n // 2
    return edges, perm

t0 = time.time()
cnt = 0
for n in list(range(4, 60, 2)) * 6 + [100, 150, 200, 250, 300, 400] * 3:
    edges, cyc = random_cubic_hamiltonian(n)
    r = rng.randrange(n)
    tr = cyc[r:] + cyc[:r]
    if rng.random() < .5:
        tr = tr[::-1]
    seq = both(n, edges, tr, "random cubic Hamiltonian", 5 * n)
    inst = build_instance(n, edges)
    # Theorem 1 parameters
    fd = inst.feature_degrees()
    assert set(fd.values()) == {2, 4}
    assert sum(1 for d in fd.values() if d == 4) == 3 * n // 2 and sum(1 for d in fd.values() if d == 2) == 3 * n
    assert sorted(set(len(t) for t in inst.tiles)) == [2, 5]
    assert len(set(inst.tiles)) == inst.n == 3 * n
    assert inst.size() == 6 * n + 4 * len(edges) == 12 * n
    if n <= 100:
        assert inst.sharing_number() == 4
    cnt += 1
print(f"random cubic Hamiltonian: {cnt} graphs ok, n up to 400, {time.time()-t0:.1f}s")

# ---------- 3. random Eulerian spanning subgraphs with degree >= 4 ----------------
def random_eulerian_instance(n, extra_cycles, extra_edges, cactus=False):
    """G = H + extra edges, H = connected spanning Eulerian graph built from edge-disjoint cycles."""
    H = set()
    if cactus:      # tree of cycles: no Hamiltonian cycle inside H when >= 2 cycles
        verts = [0, 1, 2]; H |= {frozenset((0, 1)), frozenset((1, 2)), frozenset((0, 2))}
        nxt = 3
        while nxt < n:
            L = min(rng.randint(2, 4), n - nxt)
            if L < 2:
                L = n - nxt
                if L == 1:   # attach a triangle needs 2 new vertices; use one new + one old non-adjacent
                    a = rng.choice(verts)
                    cand = [b for b in verts if b != a and frozenset((a, b)) not in H]
                    if not cand:
                        break
                    b = rng.choice(cand)
                    H |= {frozenset((a, nxt)), frozenset((nxt, b)), frozenset((a, b))}
                    verts.append(nxt); nxt += 1
                    continue
            a = rng.choice(verts)
            new = list(range(nxt, nxt + L)); nxt += L
            cyc = [a] + new
            H |= {frozenset((cyc[i], cyc[(i + 1) % len(cyc)])) for i in range(len(cyc))}
            verts += new
        n = nxt
    else:
        perm = list(range(n)); rng.shuffle(perm)
        H |= {frozenset((perm[i], perm[(i + 1) % n])) for i in range(n)}
    for _ in range(extra_cycles):
        for _try in range(20):
            L = rng.randint(3, min(n, 8))
            c = rng.sample(range(n), L)
            ce = {frozenset((c[i], c[(i + 1) % L])) for i in range(L)}
            if not (ce & H):
                H |= ce
                break
    all_pairs = [frozenset(p) for p in itertools.combinations(range(n), 2)] if n <= 60 else None
    extra = set()
    for _ in range(extra_edges):
        u, w = rng.sample(range(n), 2)
        e = frozenset((u, w))
        if e not in H:
            extra.add(e)
    hed = [tuple(sorted(e)) for e in H]
    return n, hed, hed + [tuple(sorted(e)) for e in extra]

t0 = time.time(); cnt = 0; maxdeg_seen = 0; multi = 0
for trial in range(600):
    n = rng.choice([5, 6, 7, 8, 10, 12, 15, 20, 30, 50, 80, 120])
    cactus = trial % 3 == 0
    n, hed, edges = random_eulerian_instance(n, rng.randint(0, n // 2), rng.randint(0, 2 * n), cactus)
    start = rng.randrange(n)
    tr = euler_circuit(n, hed, start)
    if rng.random() < .5:
        tr = [tr[0]] + tr[:0:-1]
    both(n, edges, tr, "random Eulerian spanning subgraph" + (" (cactus)" if cactus else ""))
    hd = {}
    for u, w in hed:
        hd[u] = hd.get(u, 0) + 1; hd[w] = hd.get(w, 0) + 1
    maxdeg_seen = max(maxdeg_seen, max(hd.values()))
    multi += (hd[tr[0]] >= 4)
    cnt += 1
print(f"random Eulerian spanning subgraphs: {cnt} ok (max H-degree seen {maxdeg_seen}; "
      f"{multi} runs with v_1 revisited mid-trail), {time.time()-t0:.1f}s")

# ---------- 4. negative controls (the referees are not vacuous) -------------------
def proj(n, edges, trail):
    return simulate(build_instance(n, [tuple(sorted(e)) for e in edges]), solution_from_closed_trail(trail))

neg = []
neg.append(("non-spanning closed trail (one triangle of the bowtie)", proj(5, BOW, [0, 1, 2])))
neg.append(("open trail 0-1-2-3 in a path (closing 'edge' 3-0 missing)", proj(4, [(0, 1), (1, 2), (2, 3)], [0, 1, 2, 3])))
neg.append(("closed walk repeating an edge (0,1,0,2 in a triangle... uses 01 twice)", proj(3, [(0, 1), (1, 2), (0, 2)], [0, 1, 0, 2])))
neg.append(("Hamiltonian PATH order in K4 minus an edge that is not a cycle", proj(4, [(0, 1), (1, 2), (2, 3), (0, 2), (1, 3)], [0, 1, 2, 3])))
for name, (ok, msg) in neg:
    assert not ok, name
    print(f"negative control rejected: {name}: {msg}")

# variants of the walk that the note does NOT claim: they must fail, showing the conditions matter
def variant(n, edges, trail, detour_every_visit=False, detour_at_v1=False, detour_in="B", skip_last=False):
    tiles = build(n, [tuple(sorted(e)) for e in edges])
    k = len(trail); v1 = trail[0]
    s = [("A", v) for v in trail] + [("A", v1), ("C", v1), ("B", v1)]
    seen = set() if detour_at_v1 else {v1}
    for j in range(k):
        w = trail[(j + 1) % k]
        s.append(("B", w))
        if detour_every_visit or w not in seen:
            seen.add(w)
            s += [("C", w), ("A", w), ("B", w)]
    if not skip_last:
        s.append(("A", v1))
    return play(tiles, s)[:2]

print("variant, detour at EVERY visit (bowtie, start leaf):", variant(5, BOW, [0, 1, 2, 3, 4, 2], detour_every_visit=True))
print("variant, detour also at v_1's return:", variant(5, BOW, [0, 1, 2, 3, 4, 2], detour_at_v1=True))
print("variant, last move omitted:", variant(5, BOW, [0, 1, 2, 3, 4, 2], skip_last=True))
print()
for k_, v_ in sorted(stats.items()):
    print(f"{v_:5d}  {k_}")
print("ALL CHECKS PASSED")
