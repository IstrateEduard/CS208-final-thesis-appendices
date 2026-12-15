"""All per-instance checks for the IF direction (Section 4 of tiles_sharing2.md)."""
import os, sys, random
from itertools import combinations
sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", "..", "..")))
import myref
from tiles import reduction_share2 as R
from tiles.game import simulate

STATS = {"instances": 0, "circuits": 0, "code_walks": 0, "patterns": set(), "transitions": set()}


class Fail(Exception):
    pass


def params(T, N, n, edges):
    """Theorem 4 parameter claims.  Returns dict of measured values.
    table: pair of tiles -> set of common features (built feature by feature)."""
    table = {}
    for f, tiles in N.items():
        for X, Y in combinations(tiles, 2):
            table.setdefault(frozenset((X, Y)), set()).add(f)
    share = max(len(c) for c in table.values())
    fd = sorted(set(len(v) for v in N.values()))
    ts = sorted(set(len(v) for v in T.values()))
    return {"tiles": len(T), "share": share, "featdeg": fd, "tilesizes": ts, "table": table}


def check(n, edges, cycle, port=None, rng=None, n_fleury=1, n_splice=1, n_code=1, compare_code=True, light=False):
    rng = rng or random.Random(0)
    edges = sorted(tuple(sorted(e)) for e in edges)
    T, N, port = myref.build_J(n, edges, port)
    is_default = (port == myref.default_ports(n, edges))
    # --- instance equals the code's instance (only meaningful with the code's port rule)
    if compare_code and is_default:
        inst, index = R.build(n, edges)
        code_T = {t: set(inst.tiles[i]) for t, i in index.items()}
        if code_T != T:
            raise Fail("my J(G) differs from tiles.reduction_share2.build")
    # --- parameters
    if not light:
        p = params(T, N, n, edges)
        if p["tiles"] != 15 * n: raise Fail("tile count")
        if p["share"] != 2: raise Fail(f"sharing number {p['share']}")
        if not set(p["featdeg"]) <= {2, 4}: raise Fail(f"feature degrees {p['featdeg']}")
        if max(p["tilesizes"]) > 7: raise Fail("tile size > 7")
        table = p["table"]
    labels, lap, sel, a_of, b_of = myref.plan(n, edges, cycle, port)
    PL = set(labels)
    # --- the plan is a valid partner structure: for every feature its plan pairs partition N(f)
    byf = {}
    for e, fs in labels.items():
        for f in fs:
            byf.setdefault(f, []).append(e)
    for f, tiles in N.items():
        cov = [x for e in byf.get(f, []) for x in e]
        if sorted(cov, key=repr) != sorted(tiles, key=repr):
            raise Fail(f"plan pairs of {f} do not partition N(f)")
    # every label is a set of common features of the pair
    for e, fs in labels.items():
        X, Y = tuple(e)
        if not fs <= (T[X] & T[Y]):
            raise Fail("label not common")
    # --- compare PL with the code's planned pair set / lap
    if compare_code and is_default:
        clap, cpairs = R.planned_edges(n, edges, cycle)
        if cpairs != PL: raise Fail("PL differs from code planned_edges")
        if clap != lap: raise Fail("lap differs from code lap")
    # --- Lemma 3: lap pairs distinct, in PL, closed; degrees; rest even + connected + spanning
    lap_pairs = [frozenset((lap[t], lap[t + 1])) for t in range(len(lap) - 1)]
    if len(set(lap_pairs)) != len(lap_pairs): raise Fail("lap repeats a pair")
    if not set(lap_pairs) <= PL: raise Fail("lap pair not in PL")
    if lap[0] != lap[-1]: raise Fail("lap not closed")
    if any(len(e) != 2 for e in lap_pairs): raise Fail("lap stays on a tile")
    deg = {t: 0 for t in T}
    for e in PL:
        for x in e: deg[x] += 1
    for v in range(n):
        i, j = sel[v]
        third = ({1, 2, 3} - {i, j}).pop()
        exp = {}
        for k in (1, 2, 3):
            exp[("P", v, k)] = exp[("Q", v, k)] = 4 if k == third else 6
            exp[("Z", v, k)] = 2
        for ij in myref.PAIRS:
            exp[("U", v) + ij] = exp[("W", v) + ij] = 4 if ij == (i, j) else 2
        for t, d in exp.items():
            if deg[t] != d: raise Fail(f"deg_PL({t}) = {deg[t]}, note says {d}")
    rest = PL - set(lap_pairs)
    rdeg = {t: 0 for t in T}
    radj = {}
    for e in rest:
        a, b = tuple(e)
        rdeg[a] += 1; rdeg[b] += 1
        radj.setdefault(a, set()).add(b); radj.setdefault(b, set()).add(a)
    if any(d % 2 for d in rdeg.values()): raise Fail("odd degree in rest")
    if any(d == 0 for d in rdeg.values()): raise Fail("rest misses a tile")
    if not myref.connected(radj, list(T)): raise Fail("rest not connected")
    # --- Lemma 4 for the first lap: play it, each move deletes exactly its label
    board = {t: set(fs) for t, fs in T.items()}
    for e in lap_pairs:
        X, Y = tuple(e)
        common = board[X] & board[Y]
        if common != labels[e]:
            raise Fail(f"lap move {sorted(e)} deletes {common}, label {labels[e]}")
        board[X] -= common; board[Y] -= common
    # --- Lemma 4 static certificate for "ANY Eulerian circuit":
    #     after the lap, for every remaining pair e={X,Y}: live(X) & live(Y) == L(e).
    #     (Order-independent: a feature of L(e) is removed from X only by a move along e,
    #      since the plan pairs of a feature are disjoint; and live sets only shrink.)
    for e in rest:
        X, Y = tuple(e)
        if board[X] & board[Y] != labels[e]:
            raise Fail(f"after lap, pair {sorted(e)} shares {board[X] & board[Y]} but label is {labels[e]}")
    # also: no two different pairs at the same tile have a common label feature
    for f, es in byf.items():
        seen = set()
        for e in es:
            if seen & set(e): raise Fail("plan pairs of a feature overlap")
            seen |= set(e)
    # --- replay random circuits with my referee, demanding deleted == label at every move
    def replay(seq):
        ok, msg, deleted = myref.play(T, seq)
        if not ok: raise Fail(f"walk rejected by my referee: {msg}")
        used = set()
        for k in range(1, len(seq)):
            e = frozenset((seq[k - 1], seq[k]))
            if e in used: raise Fail("pair used twice")
            used.add(e)
            if deleted[k - 1] != labels.get(e): raise Fail("move deletes != label")
        if used != PL: raise Fail("walk does not use exactly PL")
    for _ in range(n_fleury):
        replay(lap + myref.fleury_random(rest, lap[-1], rng)[1:]); STATS["circuits"] += 1
    for _ in range(n_splice):
        replay(lap + myref.splice_random(rest, lap[-1], rng)[1:]); STATS["circuits"] += 1
    # --- code's own walks: my referee AND tiles.game.simulate (only default ports)
    if is_default and n_code:
        inst, index = R.build(n, edges)
        inv = {i: t for t, i in index.items()}
        for _ in range(n_code):
            seq = R.solution_from_cycle(n, edges, list(cycle), index, rng)
            ok2, msg2 = simulate(inst, seq)
            names = [inv[i] for i in seq]
            ok1, msg1, _d = myref.play(T, names)
            if not (ok1 and ok2): raise Fail(f"code walk rejected: mine={msg1} theirs={msg2}")
            replay(names)
            STATS["code_walks"] += 1
    # --- pattern bookkeeping
    degv = {v: 0 for v in range(n)}
    for u, w in edges:
        degv[u] += 1; degv[w] += 1
    for t in range(n):
        v = cycle[t]; w = cycle[(t + 1) % n]
        used_ports = sorted(port[k] for k in port if k[0] == v)
        STATS["patterns"].add((a_of[v], b_of[v], tuple(used_ports)))
        STATS["transitions"].add((b_of[v], a_of[w]))
    STATS["instances"] += 1
    return T, labels, lap, rest


def ham_cycles(n, edges):
    """All Hamiltonian cycles of G as vertex lists starting at 0, one per direction."""
    nb = {v: set() for v in range(n)}
    for u, w in edges:
        nb[u].add(w); nb[w].add(u)
    out = []
    def ext(path, seen):
        if len(path) == n:
            if path[0] in nb[path[-1]]:
                out.append(list(path))
            return
        for y in sorted(nb[path[-1]]):
            if y not in seen:
                seen.add(y); path.append(y)
                ext(path, seen)
                path.pop(); seen.discard(y)
    if n >= 3:
        ext([0], {0})
    return out
