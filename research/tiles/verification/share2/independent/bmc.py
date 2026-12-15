"""Rule-level exact decision by SAT (bounded model checking of the game itself).
Uses ONLY the rules: a play is a sequence of at most size/2 standard moves (each standard move
deletes at least two feature occurrences).  No Facts 1-3, no parity, no structure.
Variables: at[t][tile], live[t][tile][feature]; a move from X to Y deletes exactly the features
live on both."""
import sys, time, itertools
from pysat.solvers import Cadical153


def encode(inst):
    n = inst.n
    occ = [(i, f) for i in range(n) for f in sorted(inst.tiles[i], key=str)]
    T = len(occ) // 2
    nv = [0]
    def new():
        nv[0] += 1; return nv[0]
    cl = []
    carriers = {}
    for i, f in occ:
        carriers.setdefault(f, []).append(i)
    at = [[new() for i in range(n)] for t in range(T + 1)]
    live = [{o: new() for o in occ} for t in range(T + 1)]
    fin = [new() for t in range(T + 1)]
    for t in range(T + 1):
        cl.append(at[t][:])
        for i in range(n):
            for j in range(i):
                cl.append([-at[t][i], -at[t][j]])
        # fin[t] <-> no live occurrence
        for o in occ:
            cl.append([-fin[t], -live[t][o]])
        cl.append([fin[t]] + [live[t][o] for o in occ])
    for o in occ:
        cl.append([live[0][o]])
    for t in range(T):
        dvars = []
        hit = {o: [] for o in occ}
        for f, cs in carriers.items():
            for X in cs:
                for Y in cs:
                    if X == Y:
                        continue
                    m = new()
                    lits = [at[t][X], at[t + 1][Y], live[t][(X, f)], live[t][(Y, f)]]
                    for l in lits:
                        cl.append([-m, l])
                    cl.append([m] + [-l for l in lits])
                    dvars.append(m)
                    hit[(X, f)].append(m); hit[(Y, f)].append(m)
        # a move must be standard unless the board is already empty
        cl.append([fin[t]] + dvars)
        for i in range(n):
            cl.append([fin[t], -at[t][i], -at[t + 1][i]])
        for o in occ:
            # live[t+1][o] <-> live[t][o] and no hit
            cl.append([-live[t + 1][o], live[t][o]])
            for m in hit[o]:
                cl.append([-live[t + 1][o], -m])
            cl.append([live[t + 1][o], -live[t][o]] + hit[o])
    cl.append([fin[T]])
    return cl, at, T


def decide(inst):
    if any(c % 2 for c in inst.feature_counts().values()):
        pass  # no shortcut: let the solver decide
    cl, at, T = encode(inst)
    s = Cadical153(bootstrap_with=cl)
    ok = s.solve()
    walk = None
    if ok:
        model = set(l for l in s.get_model() if l > 0)
        walk = [next(i for i in range(inst.n) if at[t][i] in model) for t in range(T + 1)]
        # drop trailing stutter
        out = [walk[0]]
        for w in walk[1:]:
            out.append(w)
        walk = out
    s.delete()
    return ok, walk, len(cl)


if __name__ == "__main__":
    import random, networkx as nx
    from engine import Inst, brute, referee
    from builder import build
    if sys.argv[1] == "selftest":
        rng = random.Random(3); agree = dis = 0
        for it in range(400):
            nt = rng.randint(3, 6); nf = rng.randint(2, 6)
            tiles = [set() for _ in range(nt)]
            for f in range(nf):
                k = rng.choice([2, 2, 4]) if nt >= 4 else 2
                for i in rng.sample(range(nt), k):
                    tiles[i].add("f%d" % f)
            I = Inst(tiles)
            a = brute(I)[0]; b = decide(I)[0]
            if a == b: agree += 1
            else: dis += 1; print("DISAGREE", tiles, a, b)
        print("BMC vs brute force on random instances: agree=%d disagree=%d" % (agree, dis))
    else:
        G = {"K1": nx.empty_graph(1), "K2": nx.path_graph(2), "P3": nx.path_graph(3), "C3": nx.cycle_graph(3)}[sys.argv[1]]
        inst = build(G)[0]
        t0 = time.time()
        ok, walk, ncl = decide(inst)
        print("BMC J(%s): tiles=%d clauses=%d -> %s  time=%.1fs" % (sys.argv[1], inst.n, ncl, "SOLVABLE" if ok else "NOT SOLVABLE (UNSAT)", time.time() - t0), flush=True)
