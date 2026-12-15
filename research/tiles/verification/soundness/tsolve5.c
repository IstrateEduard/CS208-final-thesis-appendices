/* Exact solver for teleport-free Tiles on instances I(G), with symmetry reduction.
 * Same rules, same memoised DFS and the same two pruning levels as tsolve.c / tsolve2.c, plus:
 *
 * SYMMETRY (sym=1).  Layout required and VERIFIED at start-up: tiles 3v, 3v+1, 3v+2 (A_v, B_v, C_v) and features
 * a_v=3v, c_v=3v+1, d_v=3v+2, with  B_v = A_v with c_v replaced by d_v,  C_v = {c_v, d_v},  and c_v, d_v on no other
 * tile.  Then for every v the map g_v: A_v <-> B_v (tiles), c_v <-> d_v (features), everything else fixed, maps the
 * instance to itself.  Solvability of a state (current tile, board) is invariant under g_v.  The g_v commute and
 * move disjoint tiles, so a state is replaced by the lexicographically smaller of {s, g_v(s)} for each v separately.
 * Winning walks are translated back to real tile indices before printing (and re-checked by the Python referee).
 *
 * Args: prune(0|1|2) maxstates sym(0|1).  Input/Output as tsolve.c. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#define MAXT 40
typedef unsigned __int128 u128;
static int n, prune, sym;
static uint64_t live[MAXT];
static int incbit[MAXT][64];
static int ninc;
typedef struct { uint64_t lo, hi; } ent;
static ent *tab; static uint64_t cap, cnt, maxstates = 0;
static int path[512], plen; static uint64_t pmask[512];

static inline uint64_t hsh(uint64_t lo, uint64_t hi){
    uint64_t x = lo * 0x9E3779B97F4A7C15ULL ^ (hi + 0x632BE59BD9B4E019ULL) * 0xC2B2AE3D27D4EB4FULL;
    x ^= x >> 29; x *= 0xBF58476D1CE4E5B9ULL; x ^= x >> 32; return x;
}
static int lookup_or_slot(uint64_t lo, uint64_t hi, uint64_t *slot){
    uint64_t i = hsh(lo,hi) & (cap-1);
    while (tab[i].lo | tab[i].hi){
        if (tab[i].lo==lo && tab[i].hi==hi) return 1;
        i = (i+1) & (cap-1);
    }
    *slot = i; return 0;
}
static void grow(void){
    ent *old = tab; uint64_t oc = cap; cap <<= 1;
    tab = calloc(cap, sizeof(ent)); if(!tab){printf("LIMIT\nstates=%llu\n",(unsigned long long)cnt); exit(2);}
    cnt = 0;
    for (uint64_t i=0;i<oc;i++) if (old[i].lo|old[i].hi){ uint64_t s; lookup_or_slot(old[i].lo,old[i].hi,&s); tab[s]=old[i]; cnt++; }
    free(old);
}
static void insert(uint64_t lo, uint64_t hi){
    uint64_t s;
    if (lookup_or_slot(lo,hi,&s)) return;
    tab[s].lo=lo; tab[s].hi=hi; cnt++;
    if (cnt*10 > cap*7) grow();
}
static int prunable1(int pos){
    int lv[MAXT], nl=0; for(int i=0;i<n;i++) if(live[i]) lv[nl++]=i;
    int seen[MAXT]={0}, st[MAXT], sp=0, ns=1; seen[pos]=1; st[sp++]=pos;
    while(sp){ int x=st[--sp]; for(int k=0;k<nl;k++){int y=lv[k]; if(!seen[y] && (live[x]&live[y])){seen[y]=1; ns++; st[sp++]=y;}} }
    if (ns!=nl) return 1;
    int ends=0;
    for(int k=0;k<nl;k++){ int i=lv[k]; if(i==pos) continue; int d=0;
        for(int q=0;q<nl;q++){int j=lv[q]; if(j!=i && (live[i]&live[j])) d++;}
        if(d==1 && ++ends>1) return 1; }
    return 0;
}
/* level 2: see tsolve2.c (forced pairs; a tile all of whose live pairs are forced has a fixed remaining degree) */
static int prunable2(int pos){
    int cntf[64]; memset(cntf,0,sizeof(cntf));
    for(int i=0;i<n;i++) for(uint64_t m=live[i];m;m&=m-1) cntf[__builtin_ctzll(m)]++;
    uint64_t two=0; for(int f=0;f<64;f++){ if(cntf[f]==1) return 1; if(cntf[f]==2) two|=1ULL<<f; }
    int odd=0, pos_closed=0;
    for(int i=0;i<n;i++){ if(!live[i]) continue; int d=0, allforced=1;
        for(int j=0;j<n;j++){ if(j==i) continue; uint64_t c=live[i]&live[j]; if(!c) continue; d++; if(!(c&two)) allforced=0; }
        if(!allforced) continue;
        if(i==pos){ if(d%2==0) pos_closed=1; }
        else if(d&1) odd++;
    }
    if(odd>1) return 1;
    if(pos_closed && odd>0) return 1;
    return 0;
}
static inline uint64_t phi(uint64_t x,int v){ uint64_t c=(x>>(3*v+1))&1, d=(x>>(3*v+2))&1; if(c!=d) x^=(3ULL<<(3*v+1)); return x; }
/* returns mask of vertices v whose g_v was applied; updates live[] and *pos */
static uint64_t canonicalize(int *pos){
    uint64_t mask=0;
    for(int v=0;v<n/3;v++){ int A=3*v,B=A+1,C=A+2;
        uint64_t a0=live[A], b0=live[B], c0=live[C]; int p0 = (*pos==A)?0:(*pos==B)?1:2;
        uint64_t a1=phi(b0,v), b1=phi(a0,v), c1=phi(c0,v); int p1 = (*pos==B)?0:(*pos==A)?1:2;
        int less = 0;
        if(a1!=a0) less = a1<a0; else if(b1!=b0) less = b1<b0; else if(c1!=c0) less = c1<c0; else less = p1<p0;
        if(less){ live[A]=a1; live[B]=b1; live[C]=c1; if(*pos==A)*pos=B; else if(*pos==B)*pos=A; mask|=1ULL<<v; }
    }
    return mask;
}
static int dfs(int pos){
    int any=0; for(int i=0;i<n;i++) if(live[i]){any=1;break;}
    if(!any) return 1;
    if(!live[pos]) return 0;
    u128 key=0; for(int i=0;i<n;i++) for(uint64_t m=live[i];m;m&=m-1) key|=((u128)1)<<incbit[i][__builtin_ctzll(m)];
    uint64_t lo=(uint64_t)key, hi=(uint64_t)(key>>64) | ((uint64_t)(pos+1)<<58);
    uint64_t s; if (lookup_or_slot(lo,hi,&s)) return 0;
    if (prune>=1 && prunable1(pos)) { insert(lo,hi); return 0; }
    if (prune>=2 && prunable2(pos)) { insert(lo,hi); return 0; }
    uint64_t savel[MAXT]; memcpy(savel,live,sizeof(uint64_t)*n);
    for(int b=0;b<n;b++){
        if(b==pos) continue;
        uint64_t c = live[pos]&live[b];
        if(!c) continue;
        live[pos]&=~c; live[b]&=~c;
        int np=b; uint64_t mk = sym ? canonicalize(&np) : 0;
        path[plen]=b; pmask[plen]=mk; plen++;
        if(dfs(np)) return 1;
        plen--; memcpy(live,savel,sizeof(uint64_t)*n);
    }
    insert(lo,hi);
    if (maxstates && cnt>maxstates){ printf("LIMIT\nstates=%llu\n",(unsigned long long)cnt); exit(2);}
    return 0;
}
static int realtile(int t, uint64_t acc){ int v=t/3, r=t%3; if(r<2 && (acc>>v&1)) return 3*v+(1-r); return t; }
int main(int argc,char**argv){
    prune = argc>1 ? atoi(argv[1]) : 2;
    if (argc>2) maxstates = strtoull(argv[2],0,10);
    sym = argc>3 ? atoi(argv[3]) : 1;
    if(scanf("%d",&n)!=1 || n>MAXT) return 9;
    uint64_t init[MAXT]; ninc=0;
    for(int i=0;i<n;i++){ int k; scanf("%d",&k); init[i]=0; for(int j=0;j<k;j++){int f; scanf("%d",&f); if(f<0||f>=64) return 9; init[i]|=1ULL<<f; } }
    /* every (tile, feature) slot of the original instance gets a key bit, whether or not ... (states only ever have subsets) */
    for(int i=0;i<n;i++) for(uint64_t m=init[i];m;m&=m-1) incbit[i][__builtin_ctzll(m)]=ninc++;
    if(ninc>122){fprintf(stderr,"too many incidences\n"); return 9;}
    if(sym){ /* verify the automorphisms g_v */
        if(n%3) {fprintf(stderr,"sym: layout\n"); return 8;}
        for(int v=0;v<n/3;v++){ int A=3*v,B=A+1,C=A+2; uint64_t cb=1ULL<<(3*v+1), db=1ULL<<(3*v+2);
            int ok = (phi(init[A],v)==init[B]) && (phi(init[B],v)==init[A]) && (init[C]==(cb|db)) && phi(init[C],v)==init[C];
            for(int i=0;i<n;i++) if(i!=A&&i!=B&&i!=C && (init[i]&(cb|db))) ok=0;
            if(!ok){fprintf(stderr,"sym: g_%d is not an automorphism\n",v); return 8;} }
    }
    cap=1<<16; tab=calloc(cap,sizeof(ent));
    int any=0; for(int i=0;i<n;i++) if(init[i]) any=1;
    if(!any){ printf("SOLVABLE\nstates=0\n"); return 0; }
    for(int s=0;s<n;s++){
        if(!init[s]) continue;
        memcpy(live,init,sizeof(init)); plen=0;
        int p=s; uint64_t mk0 = sym ? canonicalize(&p) : 0;
        if(dfs(p)){ printf("SOLVABLE %d",s); uint64_t acc=mk0;
            for(int i=0;i<plen;i++){ printf(" %d",realtile(path[i],acc)); acc^=pmask[i]; }
            printf("\nstates=%llu\n",(unsigned long long)cnt); return 0; }
    }
    printf("UNSOLVABLE\nstates=%llu\n",(unsigned long long)cnt);
    return 0;
}
