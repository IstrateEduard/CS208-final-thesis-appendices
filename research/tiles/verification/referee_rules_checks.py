"""Independent checks for the referee report 'rules and basics'.

Everything here is written from the wording of the paper (FUN 2026, Section 5),
not from tiles/game.py.  tiles.game is imported only to be cross-checked.

Run:  python3 research/tiles/verification/referee_rules_checks.py
"""
import itertools, os, random, sys
from collections import Counter

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
sys.path.insert(0, ROOT)
from tiles.game import Instance, simulate, solve, solve_plain  # noqa: E402

sys.setrecursionlimit(100000)


# ---------------------------------------------------------------- my own referee / solvers
def my_solve(tiles, allow_forced_teleport=False, collect_all=False, cap=None):
    """Paper rules, frozensets, no pruning except memoisation.

    Player picks any start tile.  A move goes to a tile different from the current one.
    If the two tiles share >=1 non-deleted feature, ALL common non-deleted features are
    deleted from both (standard move).  Otherwise it is a teleport; it is allowed only if
    allow_forced_teleport and the current tile is empty (forced teleport).
    Returns a winning sequence or None; with collect_all returns the list of ALL winning
    standard-move sequences (only meaningful without teleports).
    """
    n = len(tiles)
    start_state = tuple(frozenset(t) for t in tiles)
    if not any(start_state):
        return [[]] if collect_all else []
    dead = set()
    allsol = []

    def dfs(state, pos, path):
        if not any(state):
            if collect_all:
                allsol.append(list(path))
                if cap and len(allsol) >= cap:
                    raise StopIteration
                return None
            return list(path)
        key = (pos, state)
        if not collect_all and key in dead:
            return None
        for b in range(n):
            if b == pos:
                continue
            common = state[pos] & state[b]
            if common:
                nxt = list(state)
                nxt[pos] = state[pos] - common
                nxt[b] = state[b] - common
                path.append(b)
                r = dfs(tuple(nxt), b, path)
                path.pop()
                if r is not None:
                    return r
            elif allow_forced_teleport and not state[pos] and state[b]:
                path.append(b)
                r = dfs(state, b, path)
                path.pop()
                if r is not None:
                    return r
        dead.add(key)
        return None

    try:
        for s in range(n):
            r = dfs(start_state, s, [s])
            if r is not None:
                return r
    except StopIteration:
        pass
    return allsol if collect_all else None


def my_referee(tiles, seq):
    st = [set(t) for t in tiles]
    for k in range(1, len(seq)):
        a, b = seq[k - 1], seq[k]
        if a == b:
            return False
        common = st[a] & st[b]
        if not common:
            return False
        st[a] -= common
        st[b] -= common
    return not any(st)


# ---------------------------------------------------------------- graph helpers
def euler_trail_exists(nverts, edges):
    """Simple-graph Euler trail test: all edges in one component, 0 or 2 odd vertices.
    Returns (exists, odd_vertices)."""
    deg = Counter()
    adj = {}
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)
    odd = [v for v in deg if deg[v] % 2]
    if not edges:
        return True, odd
    s = edges[0][0]
    seen = {s}
    st = [s]
    while st:
        x = st.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                st.append(y)
    conn = all(u in seen for u, _ in edges)
    return (conn and len(odd) in (0, 2)), odd


def structure_graph(tiles):
    return [(("T", i), ("f", f)) for i, t in enumerate(tiles) for f in t]


def thm24_formula(tiles):
    """Euler trail of the structure graph that starts and ends at tile vertices."""
    E = structure_graph(tiles)
    ok, odd = euler_trail_exists(None, E)
    if not ok:
        return False
    return all(v[0] == "T" for v in odd)  # the two ends of an Euler trail are the odd vertices


def thm24_bruteforce(tiles):
    """Search explicitly for a trail using every edge once, starting and ending at tile vertices."""
    E = structure_graph(tiles)
    if not E:
        return True
    adj = {}
    for k, (u, v) in enumerate(E):
        adj.setdefault(u, []).append((v, k))
        adj.setdefault(v, []).append((u, k))
    used = [False] * len(E)

    def dfs(v, cnt):
        if cnt == len(E):
            return v[0] == "T"
        for w, k in adj[v]:
            if not used[k]:
                used[k] = True
                if dfs(w, cnt + 1):
                    used[k] = False
                    return True
                used[k] = False
        return False

    return any(dfs(("T", i), 0) for i in range(len(tiles)) if tiles[i])


def S_graph(tiles):
    n = len(tiles)
    return [(i, j) for i in range(n) for j in range(i + 1, n) if set(tiles[i]) & set(tiles[j])]


def sharing(tiles):
    n = len(tiles)
    return max([len(set(tiles[i]) & set(tiles[j])) for i in range(n) for j in range(i + 1, n)] or [0])


def featcount(tiles):
    c = Counter()
    for t in tiles:
        for f in t:
            c[f] += 1
    return c


# ---------------------------------------------------------------- tests
def test_A_solvers_agree(rng, trials=4000):
    """tiles.game.solve / solve_plain / simulate vs my own solver+referee, random general instances
    (multisets, empty tiles, odd features allowed)."""
    bad = 0
    for _ in range(trials):
        n = rng.randint(1, 6)
        m = rng.randint(1, 6)
        p = rng.choice([0.2, 0.4, 0.6])
        tiles = [frozenset(f for f in range(m) if rng.random() < p) for _ in range(n)]
        if rng.random() < 0.3 and n >= 2:  # force a repeated tile
            tiles[rng.randrange(n)] = tiles[rng.randrange(n)]
        mine = my_solve(tiles)
        inst = Instance(tiles)
        r1, r2 = solve(inst), solve_plain(inst)
        got = (mine is not None, r1 is not None, r2 is not None)
        if len(set(got)) != 1:
            bad += 1
            print("  DISAGREE", [sorted(t) for t in tiles], got)
        for r in (r1, r2, mine):
            if r is not None:
                if not my_referee(tiles, r) or not simulate(inst, r)[0]:
                    bad += 1
                    print("  REFEREE MISMATCH", [sorted(t) for t in tiles], r)
    return bad, trials


def test_T4_parity(rng, trials=3000):
    """Paper Theorem 4 under my reading of the rules: solvable with standard moves + forced
    teleports  <=>  every feature on an even number of tiles.  A sanity check that the
    'delete all common live features from both tiles' model is the paper's."""
    bad = 0
    for _ in range(trials):
        n = rng.randint(1, 5)
        m = rng.randint(1, 5)
        tiles = [frozenset(f for f in range(m) if rng.random() < 0.5) for _ in range(n)]
        even = all(c % 2 == 0 for c in featcount(tiles).values())
        s = my_solve(tiles, allow_forced_teleport=True) is not None
        if s != even:
            bad += 1
            print("  T4 MISMATCH", [sorted(t) for t in tiles], s, even)
    return bad, trials


def test_T24_exhaustive(nmax=5, mmax=4):
    """Paper Theorem 24 vs the note's model: ALL multisets of <= nmax tiles over <= mmax features
    with sharing number <= 1 (empty tiles included)."""
    bad = tot = solv = 0
    subsets = [frozenset(c) for r in range(mmax + 1) for c in itertools.combinations(range(mmax), r)]
    for n in range(1, nmax + 1):
        for tiles in itertools.combinations_with_replacement(subsets, n):
            if sharing(tiles) > 1:
                continue
            tot += 1
            s = my_solve(tiles) is not None
            f1, f2 = thm24_formula(tiles), thm24_bruteforce(tiles)
            solv += s
            if not (s == f1 == f2):
                bad += 1
                if bad <= 10:
                    print("  T24 MISMATCH", [sorted(t) for t in tiles], "solvable", s, "formula", f1, "brute", f2)
    return bad, tot, solv


def test_T24_random(rng, trials=3000):
    bad = tot = solv = 0
    while tot < trials:
        n = rng.randint(2, 7)
        m = rng.randint(2, 8)
        tiles = [frozenset(f for f in range(m) if rng.random() < rng.choice([0.25, 0.4])) for _ in range(n)]
        if sharing(tiles) > 1:
            continue
        tot += 1
        s = solve(Instance(tiles)) is not None
        f1 = thm24_formula(tiles)
        solv += s
        if s != f1:
            bad += 1
            print("  T24 MISMATCH", [sorted(t) for t in tiles], s, f1)
    return bad, tot, solv


def thm2_predict(tiles):
    """Note's Theorem 2: ignore empty tiles; S has an Eulerian trail."""
    ok, _ = euler_trail_exists(None, S_graph(tiles))
    if not ok:
        return False
    # connected on non-empty tiles: every non-empty tile must be incident to an S-edge
    # (automatic when every feature is on exactly two tiles), and edges are in one component.
    return True


def test_T2_exhaustive(nmax=5, fmax=7):
    """Note's Theorem 2: ALL instances with <= nmax tiles in which every feature is on exactly two
    tiles, with <= fmax features.  Such an instance = a loopless multigraph on the tiles."""
    bad = tot = solv = 0
    for n in range(1, nmax + 1):
        pairs = list(itertools.combinations(range(n), 2))
        for k in range(0, fmax + 1):
            for multi in itertools.combinations_with_replacement(pairs, k):
                tiles = [set() for _ in range(n)]
                for fid, (i, j) in enumerate(multi):
                    tiles[i].add(fid)
                    tiles[j].add(fid)
                tot += 1
                s = my_solve(tiles) is not None
                pr = thm2_predict(tiles)
                solv += s
                if s != pr:
                    bad += 1
                    if bad <= 10:
                        print("  T2 MISMATCH", [sorted(t) for t in tiles], s, pr)
    return bad, tot, solv


def test_T2_random(rng, trials=3000):
    bad = tot = solv = 0
    for _ in range(trials):
        n = rng.randint(2, 8)
        k = rng.randint(1, 14)
        tiles = [set() for _ in range(n)]
        used = []
        for fid in range(k):
            if used and rng.random() < 0.4:  # parallel feature on an already used pair -> sharing number > 1
                i, j = rng.choice(used)
            else:
                i, j = rng.sample(range(n), 2)
            used.append((i, j))
            tiles[i].add(fid)
            tiles[j].add(fid)
        tot += 1
        s = solve(Instance(tiles)) is not None
        pr = thm2_predict(tiles)
        solv += s
        if s != pr:
            bad += 1
            print("  T2 MISMATCH", [sorted(t) for t in tiles], s, pr)
    return bad, tot, solv


def my_solve_no_revisit(tiles):
    """ALTERNATIVE (rejected) reading: 'new tile' = a tile never visited before."""
    n = len(tiles)

    def dfs(state, pos, seen):
        if not any(state):
            return True
        for b in range(n):
            if b in seen:
                continue
            common = state[pos] & state[b]
            if common:
                nxt = list(state)
                nxt[pos] = state[pos] - common
                nxt[b] = state[b] - common
                if dfs(tuple(nxt), b, seen | {b}):
                    return True
        return False

    st = tuple(frozenset(t) for t in tiles)
    return (not any(st)) or any(dfs(st, s, {s}) for s in range(n))


def test_reduction_independent(nmax=4):
    """Outside my lens, cheap: Theorem 3 on all connected graphs with <= nmax vertices using MY solver
    (not tiles.game) on the instance built by tiles.reduction_v2."""
    from tiles.reduction_v2 import build_instance, spanning_closed_trail, solution_from_closed_trail
    bad = tot = 0
    for n in range(2, nmax + 1):
        allp = list(itertools.combinations(range(n), 2))
        for mask in range(1, 1 << len(allp)):
            E = [allp[k] for k in range(len(allp)) if mask >> k & 1]
            ok, _ = euler_trail_exists(None, E)
            adj = {v: set() for v in range(n)}
            for u, v in E:
                adj[u].add(v); adj[v].add(u)
            seen = {0}; st = [0]
            while st:
                x = st.pop()
                for y in adj[x]:
                    if y not in seen:
                        seen.add(y); st.append(y)
            if len(seen) != n:
                continue
            tot += 1
            inst = build_instance(n, E)
            tr = spanning_closed_trail(n, E)
            s = my_solve(inst.tiles) is not None
            if s != (tr is not None):
                bad += 1; print("  THM3 MISMATCH", n, E, s, tr)
            if tr is not None and not my_referee(inst.tiles, solution_from_closed_trail(tr)):
                bad += 1; print("  EXPLICIT WALK REJECTED", n, E, tr)
    return bad, tot


def test_facts(rng, trials=1500):
    """Facts 1-3 on EVERY teleport-free solution of random small instances; Fact 1 also on every
    legal standard-move prefix (it does not need the walk to be a solution)."""
    bad = nsol = ninst = 0
    for _ in range(trials):
        n = rng.randint(2, 5)
        m = rng.randint(1, 5)
        tiles = [frozenset(f for f in range(m) if rng.random() < 0.55) for _ in range(n)]
        if rng.random() < 0.3:
            tiles[rng.randrange(n)] = tiles[rng.randrange(n)]
        sols = my_solve(tiles, collect_all=True, cap=300)
        if not sols or sols == [[]]:
            continue
        ninst += 1
        for seq in sols:
            nsol += 1
            st = [set(t) for t in tiles]
            pairs = []
            partner = {}  # (feature, tile) -> partner tile
            for k in range(1, len(seq)):
                a, b = seq[k - 1], seq[k]
                common = st[a] & st[b]
                for f in common:
                    if (f, a) in partner or (f, b) in partner:
                        bad += 1; print("  FACT2: feature deleted twice from a tile", tiles, seq)
                    partner[(f, a)] = b
                    partner[(f, b)] = a
                st[a] -= common
                st[b] -= common
                pairs.append(frozenset((a, b)))
            if len(pairs) != len(set(pairs)):
                bad += 1; print("  FACT1 FAILS", tiles, seq)
            if len(pairs) > n * (n - 1) // 2 or 2 * len(pairs) > sum(len(t) for t in tiles):
                bad += 1; print("  MOVE BOUND FAILS", tiles, seq)
            for i, t in enumerate(tiles):
                for f in t:
                    q = partner.get((f, i))
                    if q is None or q == i or f not in tiles[q] or partner.get((f, q)) != i:
                        bad += 1; print("  FACT2 FAILS", tiles, seq, f, i)
            P = set(pairs)
            for i, t in enumerate(tiles):
                nb = {next(iter(e - {i})) for e in P if i in e}
                if nb != {partner[(f, i)] for f in t}:
                    bad += 1; print("  FACT3 FAILS", tiles, seq, i)
            deg = Counter(x for e in P for x in e)
            odd = sorted(v for v in deg if deg[v] % 2)
            exp = [] if seq[0] == seq[-1] else sorted({seq[0], seq[-1]})
            if odd != exp:
                bad += 1; print("  PARITY FAILS", tiles, seq, odd)
    return bad, ninst, nsol


def test_examples():
    out = []
    claw = [{"a1", "a2", "b1", "b2", "c1", "c2"}, {"a1", "a2"}, {"b1", "b2"}, {"c1", "c2"}]
    out.append(("claw: structure graph has Euler trail from/to tiles", thm24_bruteforce(claw), True))
    out.append(("claw: S has Euler trail", thm2_predict(claw), False))
    out.append(("claw: solvable", my_solve(claw) is not None, False))
    other = [{"a"}, {"a", "b", "c"}, {"b", "c", "d"}, {"d"}]  # my example for 'the other way round'
    out.append(("path with doubled middle: structure graph has Euler trail from/to tiles", thm24_bruteforce(other), False))
    out.append(("path with doubled middle: S has Euler trail", thm2_predict(other), True))
    out.append(("path with doubled middle: solvable", my_solve(other) is not None, True))
    # edge cases around empty tiles / repeated tiles
    out.append(("{a},{a},{}  solvable (empty tile is harmless)", my_solve([{"a"}, {"a"}, set()]) is not None, True))
    out.append(("all tiles empty  solvable", my_solve([set(), set()]) is not None, True))
    out.append(("two equal tiles {a,b},{a,b}  solvable in one move", my_solve([{"a", "b"}, {"a", "b"}]) == [0, 1], True))
    out.append(("{f}x4  not solvable (pair removal strands the walk)", my_solve([{"f"}] * 4) is not None, False))
    return out


if __name__ == "__main__":
    rng = random.Random(20261119)
    print("A  tiles.game solve/solve_plain/simulate vs independent solver:", test_A_solvers_agree(rng))
    print("T4 parity theorem under the same rule model (bad, trials):", test_T4_parity(rng))
    print("Facts 1-3 + move bounds + parity on all solutions (bad, instances, solutions):", test_facts(rng))
    for name, got, exp in test_examples():
        print(("ok  " if got == exp else "BAD ") + name, "->", got)
    print("T2 random (bad, total, solvable):", test_T2_random(rng))
    print("T24 random (bad, total, solvable):", test_T24_random(rng))
    print("T2 exhaustive n<=5 tiles, <=7 features (bad, total, solvable):", test_T2_exhaustive(5, 7))
    print("T24 exhaustive n<=5 tiles, <=4 features (bad, total, solvable):", test_T24_exhaustive(5, 4))
    print("T24 exhaustive n<=4 tiles, <=5 features (bad, total, solvable):", test_T24_exhaustive(4, 5))
    print("T2 exhaustive n<=6 tiles, <=5 features (bad, total, solvable):", test_T2_exhaustive(6, 5))
    tri = [{"a", "b"}, {"a", "c"}, {"b", "c"}]
    print("revisit discriminator {a,b},{a,c},{b,c}: Thm24 Euler =", thm24_bruteforce(tri),
          "| revisits allowed =", my_solve(tri) is not None, "| no-revisit reading =", my_solve_no_revisit(tri))
    print("Theorem 3 with my own solver, all connected graphs on 2..4 vertices (bad, graphs):", test_reduction_independent(4))
