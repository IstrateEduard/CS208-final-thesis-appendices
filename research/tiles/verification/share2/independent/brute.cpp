// Raw exact brute force for teleport-free Tiles over game states (memoised DFS).
// State = (current tile, remaining features of every tile). No structural facts.
// Input file: n, then per tile: k f1 ... fk  (feature ids).  Needs n <= 31, <= 8 features per tile.
// Usage: brute inst.txt time_limit_sec log2_slots [prune]
//   prune=1 adds only a rule-level dead-end test: every non-empty tile must be reachable from
//   the current tile through pairs of tiles that still share a live feature.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <ctime>
#include <map>
using namespace std;
struct Key { uint8_t b[32]; };
static int n; static vector<vector<int>> T;
struct Sh { int y; int cnt; uint8_t bx[8], by[8]; };
static vector<vector<Sh>> nb;
static Key* table; static uint8_t* used; static uint64_t slots, mask, stored=0, visited=0;
static double tlimit; static clock_t t0; static bool timedout=false; static int prune=0;
static uint64_t maxstored;
static vector<int> path;
static inline uint64_t hashk(const Key&k){ uint64_t h=1469598103934665603ULL; const uint64_t*p=(const uint64_t*)k.b; for(int i=0;i<4;i++){ h^=p[i]; h*=0x9E3779B97F4A7C15ULL; h^=h>>29; } return h; }
// Direct-mapped, always-replace memo table: forgetting a dead state only costs time, never correctness.
static bool lookup(const Key&k){ uint64_t i=hashk(k)&mask; return used[i] && !memcmp(table[i].b,k.b,32); }
static void insert(const Key&k){ uint64_t i=hashk(k)&mask; if(!used[i]){used[i]=1;} table[i]=k; stored++; }
static bool connected(const Key&s,int cur){
  // all non-empty tiles reachable from cur via live-shared pairs
  uint32_t seen=1u<<cur; int st[32],sp=0; st[sp++]=cur;
  while(sp){ int x=st[--sp]; for(auto&e:nb[x]){ if(seen>>e.y&1) continue; bool live=false; for(int c=0;c<e.cnt;c++) if((s.b[x]&e.bx[c])&&(s.b[e.y]&e.by[c])){live=true;break;} if(live){seen|=1u<<e.y; st[sp++]=e.y;} } }
  for(int i=0;i<n;i++) if(s.b[i] && !(seen>>i&1)) return false;
  return true;
}
static bool dfs(Key s){ // s.b[31] = cur
  int cur=s.b[31];
  visited++;
  if((visited&0xFFFFF)==0){ if((double)(clock()-t0)/CLOCKS_PER_SEC>tlimit ){timedout=true;} }
  if(timedout) return false;
  for(auto&e:nb[cur]){
    uint8_t dx=0,dy=0;
    for(int c=0;c<e.cnt;c++) if((s.b[cur]&e.bx[c])&&(s.b[e.y]&e.by[c])){dx|=e.bx[c];dy|=e.by[c];}
    if(!dx) continue;
    Key t=s; t.b[cur]&=~dx; t.b[e.y]&=~dy; t.b[31]=e.y;
    bool empty=true; for(int i=0;i<n;i++) if(t.b[i]){empty=false;break;}
    if(empty){ path.push_back(e.y); return true; }
    if(lookup(t)) continue;
    if(prune && !connected(t,e.y)){ continue; }
    path.push_back(e.y);
    if(dfs(t)) return true;
    path.pop_back();
    if(timedout) return false;
    insert(t);
  }
  return false;
}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); tlimit=atof(argv[2]); int lg=atoi(argv[3]); if(argc>4) prune=atoi(argv[4]);
  if(fscanf(f,"%d",&n)!=1) return 2; T.resize(n);
  for(int i=0;i<n;i++){int k; fscanf(f,"%d",&k); T[i].resize(k); for(int j=0;j<k;j++) fscanf(f,"%d",&T[i][j]); if(k>8){fprintf(stderr,"too many features\n");return 2;}}
  if(n>31) return 2;
  nb.resize(n);
  for(int x=0;x<n;x++) for(int y=0;y<n;y++) if(x!=y){ Sh e; e.y=y; e.cnt=0; for(size_t a=0;a<T[x].size();a++) for(size_t b=0;b<T[y].size();b++) if(T[x][a]==T[y][b]){ e.bx[e.cnt]=1<<a; e.by[e.cnt]=1<<b; e.cnt++; } if(e.cnt) nb[x].push_back(e); }
  slots=1ULL<<lg; mask=slots-1; maxstored=slots*6/10;
  table=(Key*)malloc(slots*sizeof(Key)); used=(uint8_t*)calloc(slots,1);
  if(!table||!used){fprintf(stderr,"alloc failed\n");return 2;}
  t0=clock();
  Key s; memset(s.b,0,32); for(int i=0;i<n;i++) s.b[i]=(uint8_t)((1u<<T[i].size())-1);
  for(int st=0;st<n;st++){
    Key k=s; k.b[31]=st; if(lookup(k)) continue;
    path.clear(); path.push_back(st);
    if(dfs(k)){ printf("SOLVABLE start=%d moves=%zu visited=%llu stored=%llu time=%.1f\nwalk:",st,path.size()-1,(unsigned long long)visited,(unsigned long long)stored,(double)(clock()-t0)/CLOCKS_PER_SEC); for(int v:path) printf(" %d",v); printf("\n"); return 0; }
    if(timedout){ printf("UNDECIDED (limit hit) start_tiles_done=%d visited=%llu stored=%llu time=%.1f\n",st,(unsigned long long)visited,(unsigned long long)stored,(double)(clock()-t0)/CLOCKS_PER_SEC); return 0; }
    insert(k);
  }
  printf("NOT SOLVABLE (search exhausted) visited=%llu stored=%llu time=%.1f\n",(unsigned long long)visited,(unsigned long long)stored,(double)(clock()-t0)/CLOCKS_PER_SEC);
  return 0;
}
