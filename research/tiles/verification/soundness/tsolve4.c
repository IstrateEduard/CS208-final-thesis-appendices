/* Independent exact solver for teleport-free Tiles (rules only; knows nothing about the reduction).
 *
 * Input (stdin):  n            number of tiles
 *                 then n lines: k f_1 ... f_k   (feature ids, 0 <= f < 64)
 * Args: prune (0/1)  [maxstates]
 * Output: "SOLVABLE s0 s1 ... sk"  (winning tile sequence)  or  "UNSOLVABLE", then "states=<number of dead states stored>".
 *
 * Rules implemented: a move goes from the current tile a to a tile b != a with live[a] & live[b] != 0
 * and deletes live[a] & live[b] from both.  Win = all tiles empty.  Start tile is free.
 * Search: DFS over (current tile, board) with a memo table of dead states (exact, since the
 * future depends only on (current tile, board)).
 * prune=0: no pruning at all besides the memo.
 * prune=1: two sound prunings: (i) some non-empty tile is not reachable from the current tile via pairs
 *          that still share a live feature; (ii) two non-current tiles each have exactly one live neighbour.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#define MAXT 40
typedef unsigned __int128 u128;
static int n, prune;
static uint64_t live[MAXT];
static int incbit[MAXT][64];
static u128 key;            /* incidence bitset, low 120 bits */
static int ninc;
typedef struct { uint64_t lo, hi; } ent;
static ent *tab; static uint64_t cap, cnt, maxstates = 0;
static int path[512], plen;

static inline uint64_t hsh(uint64_t lo, uint64_t hi){
    uint64_t x = lo * 0x9E3779B97F4A7C15ULL ^ (hi + 0x632BE59BD9B4E019ULL) * 0xC2B2AE3D27D4EB4FULL;
    x ^= x >> 29; x *= 0xBF58476D1CE4E5B9ULL; x ^= x >> 32; return x;
}
static void grow(void);
static int lookup_or_slot(uint64_t lo, uint64_t hi, uint64_t *slot){
    uint64_t i = hsh(lo,hi) & (cap-1);
    while (tab[i].lo | tab[i].hi){
        if (tab[i].lo==lo && tab[i].hi==hi) return 1;
        i = (i+1) & (cap-1);
    }
    *slot = i; return 0;
}
static void insert(uint64_t lo, uint64_t hi){
    uint64_t s;
    if (lookup_or_slot(lo,hi,&s)) return;
    tab[s].lo=lo; tab[s].hi=hi; cnt++;
    if (cnt*10 > cap*6) grow();
}
static void grow(void){
    ent *old = tab; uint64_t oc = cap; cap <<= 1;
    tab = calloc(cap, sizeof(ent)); if(!tab){fprintf(stderr,"oom\n"); exit(3);}
    cnt = 0;
    for (uint64_t i=0;i<oc;i++) if (old[i].lo|old[i].hi){ uint64_t s; lookup_or_slot(old[i].lo,old[i].hi,&s); tab[s]=old[i]; cnt++; }
    free(old);
}
static int prunable(int pos){
    /* caller guarantees live[pos] != 0 */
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

/* prune level 2 (sound, rules only):
 * A pair {X,Y} is FORCED if some feature is live on exactly the two tiles X and Y: that feature can only be
 * deleted by a move between X and Y, so the remaining walk must use that pair.  Every remaining move uses a pair
 * that shares a live feature now (live sharing only shrinks), and no pair can be used twice.  Hence if ALL live
 * pairs at a tile X are forced, the remaining walk uses exactly deg(X) pairs at X.  The remaining walk is a trail
 * starting at pos, so: such a tile X != pos with odd deg must be the final tile (at most one of them); and if pos
 * itself is such a tile with even deg, the walk must end at pos, so there may be no odd one at all. */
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

/* prune level 3 (sound, rules only; generalises level 2):
 * Let L = pairs of tiles sharing a live feature now, F = forced pairs (some feature live on exactly these two tiles),
 * O = L \ F (optional pairs).  The set R of pairs used by the remaining walk satisfies F <= R <= L and the walk is an
 * Eulerian trail of R starting at pos, so the set of odd-degree tiles of R is empty or {pos, end}.
 * odd(R) = odd(F) xor odd(R\F), and odd(R\F) meets every connected component of the graph (live tiles, O) in an even
 * number of tiles.  So the number of O-components containing an odd number of odd(F)-tiles must be 0, or exactly 2
 * with pos in one of them. */
static int prunable3(int pos){
    int cntf[64]; memset(cntf,0,sizeof(cntf));
    for(int i=0;i<n;i++) for(uint64_t m=live[i];m;m&=m-1) cntf[__builtin_ctzll(m)]++;
    uint64_t two=0; for(int f=0;f<64;f++){ if(cntf[f]==1) return 1; if(cntf[f]==2) two|=1ULL<<f; }
    int par[MAXT], oddF[MAXT];
    for(int i=0;i<n;i++){par[i]=i; oddF[i]=0;}
    for(int i=0;i<n;i++){ if(!live[i]) continue;
        for(int j=i+1;j<n;j++){ uint64_t c=live[i]&live[j]; if(!c) continue;
            if(c&two){ oddF[i]^=1; oddF[j]^=1; }
            else { int a=i,b=j; while(par[a]!=a)a=par[a]; while(par[b]!=b)b=par[b]; if(a!=b) par[a]=b; }
        } }
    int cp[MAXT]; memset(cp,0,sizeof(cp));
    for(int i=0;i<n;i++){ if(!live[i]||!oddF[i]) continue; int a=i; while(par[a]!=a)a=par[a]; cp[a]^=1; }
    int nodd=0; for(int i=0;i<n;i++) nodd+=cp[i];
    if(nodd==0) return 0;
    if(nodd==2){ int a=pos; while(par[a]!=a)a=par[a]; if(cp[a]) return 0; }
    return 1;
}

/* canon (sound and exact, rules only): if two live features f < g are live on exactly the same set of tiles, they
 * will always be deleted together (every move that deletes one deletes the other), and the legality of every future
 * move is unchanged if g is removed from the board.  So g is removed.  Solvability from the state is unchanged, and
 * every walk found on the reduced board is a legal winning walk on the real board (re-checked by the referee). */
static int canon;
static void canonicalize(void){
    uint64_t sup[64]; memset(sup,0,sizeof(sup)); uint64_t all=0;
    for(int i=0;i<n;i++){ all|=live[i]; for(uint64_t m=live[i];m;m&=m-1) sup[__builtin_ctzll(m)]|=1ULL<<i; }
    for(uint64_t m=all;m;m&=m-1){ int g=__builtin_ctzll(m);
        for(uint64_t q=all & ((1ULL<<g)-1); q; q&=q-1){ int f=__builtin_ctzll(q);
            if(sup[f]==sup[g]){ /* drop g */
                for(uint64_t s=sup[g];s;s&=s-1){ int i=__builtin_ctzll(s); live[i]&=~(1ULL<<g); key&=~(((u128)1)<<incbit[i][g]); }
                sup[g]=0; all&=~(1ULL<<g); break; } } }
}
static int dfs(int pos){
    int any=0; for(int i=0;i<n;i++) if(live[i]){any=1;break;}
    if(!any) return 1;
    if(!live[pos]) return 0;                 /* stuck: only a teleport would be possible */
    uint64_t lo=(uint64_t)key, hi=(uint64_t)(key>>64) | ((uint64_t)(pos+1)<<56);
    uint64_t s; if (lookup_or_slot(lo,hi,&s)) return 0;
    if (prune && prunable(pos)) { insert(lo,hi); return 0; }
    if (prune>=2 && prunable3(pos)) { insert(lo,hi); return 0; }
    uint64_t savel[MAXT]; memcpy(savel,live,sizeof(uint64_t)*n); u128 savek=key;
    for(int b=0;b<n;b++){
        if(b==pos) continue;
        uint64_t c = live[pos]&live[b];
        if(!c) continue;
        for(uint64_t m=c;m;m&=m-1){int f=__builtin_ctzll(m); key &= ~(((u128)1)<<incbit[pos][f]); key &= ~(((u128)1)<<incbit[b][f]);}
        live[pos]&=~c; live[b]&=~c; path[plen++]=b;
        if(canon) canonicalize();
        if(dfs(b)) return 1;
        plen--; memcpy(live,savel,sizeof(uint64_t)*n); key=savek;
    }
    insert(lo,hi);
    if (maxstates && cnt>maxstates){ printf("LIMIT\nstates=%llu\n",(unsigned long long)cnt); exit(2);}
    return 0;
}
int main(int argc,char**argv){
    prune = argc>1 ? atoi(argv[1]) : 1;
    if (argc>2) maxstates = strtoull(argv[2],0,10);
    canon = argc>3 ? atoi(argv[3]) : 1;
    if(scanf("%d",&n)!=1 || n>MAXT) return 9;
    uint64_t init[MAXT]; ninc=0; key=0;
    for(int i=0;i<n;i++){ int k; scanf("%d",&k); init[i]=0; for(int j=0;j<k;j++){int f; scanf("%d",&f); if(f<0||f>=64) return 9; if(!(init[i]>>f&1)){ init[i]|=1ULL<<f; incbit[i][f]=ninc; key|=((u128)1)<<ninc; ninc++; } } }
    if(ninc>112){fprintf(stderr,"too many incidences\n"); return 9;}
    u128 key0=key;
    cap=1<<16; tab=calloc(cap,sizeof(ent));
    for(int s=0;s<n;s++){
        if(!init[s]) continue;
        memcpy(live,init,sizeof(init)); key=key0; plen=0; path[plen++]=s; if(canon) canonicalize();
        if(dfs(s)){ printf("SOLVABLE"); for(int i=0;i<plen;i++) printf(" %d",path[i]); printf("\nstates=%llu\n",(unsigned long long)cnt); return 0; }
    }
    int any=0; for(int i=0;i<n;i++) if(init[i]) any=1;
    if(!any){ printf("SOLVABLE\nstates=0\n"); return 0; }
    printf("UNSOLVABLE\nstates=%llu\n",(unsigned long long)cnt);
    return 0;
}
