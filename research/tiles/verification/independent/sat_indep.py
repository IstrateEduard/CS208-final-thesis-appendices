"""Second, structurally different exact decision procedure: a time-indexed SAT
encoding of the rules (bounded-length play).  Uses only the rules plus the
trivial bound 'every move deletes at least two feature occurrences, so a
teleport-free solution has at most size/2 moves'.  A 'stay' step (no move, no
change) is allowed so that shorter solutions fit the fixed horizon; stays are
removed when a walk is extracted, and the walk is replayed by the referee.
"""
from pysat.solvers import Cadical153
from tiles_indep import Inst, replay


def sat_solve(inst, want_walk=True):
    n = inst.n
    tiles = inst.tiles
    if all(len(t) == 0 for t in tiles):
        return [0] if n else []
    L = inst.size() // 2
    nv = [0]

    def new():
        nv[0] += 1
        return nv[0]

    cl = []
    at = [[new() for _ in range(n)] for _ in range(L + 1)]
    live = [{(i, f): new() for i in range(n) for f in tiles[i]} for _ in range(L + 1)]
    share = {}
    for i in range(n):
        for j in range(i + 1, n):
            c = tiles[i] & tiles[j]
            if c:
                share[(i, j)] = c
    for t in range(L + 1):
        cl.append(list(at[t]))
        for i in range(n):
            for j in range(i + 1, n):
                cl.append([-at[t][i], -at[t][j]])
    for key, v in live[0].items():
        cl.append([v])
    for key, v in live[L].items():
        cl.append([-v])
    for t in range(L):
        pair = {}
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                a, b = min(i, j), max(i, j)
                if (a, b) not in share:
                    cl.append([-at[t][i], -at[t + 1][j]])      # would be a teleport
        xs = {}                                                 # (i,f) -> list of x vars
        for (a, b), c in share.items():
            p = new()
            pair[(a, b)] = p
            # p <-> (at[t][a] & at[t+1][b]) | (at[t][b] & at[t+1][a])
            g1, g2 = new(), new()
            for g, (u, w) in ((g1, (a, b)), (g2, (b, a))):
                cl.append([-g, at[t][u]]); cl.append([-g, at[t + 1][w]])
                cl.append([g, -at[t][u], -at[t + 1][w]])
            cl.append([-p, g1, g2]); cl.append([p, -g1]); cl.append([p, -g2])
            xl = []
            for f in c:
                x = new()                                       # x <-> p & live_a_f & live_b_f
                la, lb = live[t][(a, f)], live[t][(b, f)]
                cl.append([-x, p]); cl.append([-x, la]); cl.append([-x, lb])
                cl.append([x, -p, -la, -lb])
                xl.append(x)
                xs.setdefault((a, f), []).append(x)
                xs.setdefault((b, f), []).append(x)
                cl.append([-x, -live[t + 1][(a, f)]])
                cl.append([-x, -live[t + 1][(b, f)]])
            cl.append([-p] + xl)                                # a move must delete something
        for (i, f), v in live[t].items():
            v2 = live[t + 1][(i, f)]
            cl.append([v, -v2])                                 # deleted stays deleted
            cl.append([-v, v2] + xs.get((i, f), []))            # frame axiom
    with Cadical153(bootstrap_with=cl) as s:
        if not s.solve():
            return None
        model = set(l for l in s.get_model() if l > 0)
    seq = []
    for t in range(L + 1):
        pos = [i for i in range(n) if at[t][i] in model]
        assert len(pos) == 1
        if not seq or seq[-1] != pos[0]:
            seq.append(pos[0])
    ok, msg, _ = replay(inst, seq)
    assert ok, ("SAT model does not replay", msg, seq)
    return seq
