# Independent spot check (own rules engine, does not import tiles/). Not a proof check.
import sys, itertools
sys.setrecursionlimit(100000)
def build(n, edges):
    T=[]
    for v in range(n):
        inc=[('f',)+tuple(sorted(e)) for e in edges if v in e]
        T.append(frozenset([('a',v),('c',v)]+inc))
        T.append(frozenset([('a',v),('d',v)]+inc))
        T.append(frozenset([('c',v),('d',v)]))
    return T
def solvable(T):
    n=len(T); seen=set()
    def dfs(cur,state):
        if not any(state): return True
        key=(cur,state)
        if key in seen: return False
        seen.add(key)
        for y in range(n):
            if y==cur: continue
            common=state[cur]&state[y]
            if common:
                ns=list(state); ns[cur]=state[cur]-common; ns[y]=state[y]-common
                if dfs(y,tuple(ns)): return True
        return False
    st=tuple(T)
    return any(dfs(s,st) for s in range(n))
def has_sct(n,edges):
    # spanning closed trail = connected spanning even subgraph with all degrees>=2 (n>=2)
    for r in range(len(edges)+1):
        for H in itertools.combinations(edges,r):
            deg=[0]*n
            for u,v in H: deg[u]+=1; deg[v]+=1
            if any(d%2 or d==0 for d in deg): continue
            comp={0}; ch=True
            while ch:
                ch=False
                for u,v in H:
                    if (u in comp)!=(v in comp): comp|={u,v}; ch=True
            if len(comp)==n: return True
    return False
cases={
 'P2 (one edge)':(2,[(0,1)]),
 'triangle':(3,[(0,1),(1,2),(0,2)]),
 'claw K1,3':(4,[(0,1),(0,2),(0,3)]),
 'C4':(4,[(0,1),(1,2),(2,3),(3,0)]),
 'K4 (cubic, Hamiltonian)':(4,list(itertools.combinations(range(4),2))),
 'K4 minus edge':(4,[(0,1),(0,2),(0,3),(1,2),(1,3)]),
 'bowtie (sct, not Hamiltonian)':(5,[(0,1),(1,2),(0,2),(0,3),(3,4),(0,4)]),
 'K2,3 (no sct)':(5,[(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)]),
}
for name,(n,E) in cases.items():
    T=build(n,E); s=solvable(T); h=has_sct(n,E)
    share=max(len(a&b) for a,b in itertools.combinations(T,2))
    print(f'{name:32s} tiles={len(T):2d} share={share} solvable={s} spanning_closed_trail={h} agree={s==h}')
