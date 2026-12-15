import sys, networkx as nx
from builder import build
def dump(inst, path):
    with open(path, "w") as f:
        f.write("%d\n" % inst.n)
        for t in inst.tiles:
            ids = sorted(inst.fid[x] for x in t)
            f.write("%d %s\n" % (len(ids), " ".join(map(str, ids))))
if __name__ == "__main__":
    dump(build(nx.empty_graph(1))[0], "inst_K1.txt")
    dump(build(nx.path_graph(2))[0], "inst_K2.txt")
    from engine import Inst
    dump(Inst([{"a1","a2","b1","b2","c1","c2"}, {"a1","a2"}, {"b1","b2"}, {"c1","c2"}]), "inst_claw.txt")
    dump(Inst([{"a","b"},{"b","c"},{"a","c"}]), "inst_tri.txt")
