import random, time, sys
from tiles_indep import Inst, replay, solve_plain
from sat_indep import sat_solve
from randinst import random_instance
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
from reduction_indep import build, has_spanning_closed_trail_subsets
mode = sys.argv[1]
if mode == "rand":
    rng=random.Random(777); dis=0; yes=0; t=time.time(); N=int(sys.argv[2])
    for it in range(N):
        T=random_instance(rng, allow_empty=(it%5==0)); I=Inst(T)
        a=solve_plain(I); b=sat_solve(I)
        yes+= a is not None
        if (a is None)!=(b is None): dis+=1; print("DIS",T,a,b)
    print("sat vs plain: %d instances, %d solvable, %d disagreements, %.1f s" % (N, yes, dis, time.time()-t))
else:
    for gi in map(int, sys.argv[2:]):
        G=graph_atlas_g()[gi]; nodes=sorted(G.nodes()); edges=sorted(tuple(sorted(e)) for e in G.edges())
        tiles,names=build(nodes,edges); I=Inst(tiles); t0=time.time(); s=sat_solve(I)
        print(gi, len(nodes), len(edges), s is not None, has_spanning_closed_trail_subsets(nodes,edges), round(time.time()-t0,2), flush=True)
