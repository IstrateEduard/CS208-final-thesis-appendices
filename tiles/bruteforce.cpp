// Exhaustive solver for teleport-free Tiles over game states, in C++ for speed.
// It encodes the rules of the game and nothing about the hardness proof.
//
// State = (current tile, live features of every tile).  Memoised depth-first search.
// The memo table is direct-mapped and stores full states, so a stored state is never
// confused with another one: forgetting a state costs time, never correctness.
//
// Input file:  n, then for each tile:  k f1 ... fk   (feature ids, k <= 16, n <= 31)
// Usage:       bruteforce inst.txt time_limit_sec log2_slots prune_level
//
// prune_level (each rule is a sound dead-end test, argued from the rules in the comments):
//   0  none
//   1  + every non-empty tile must be reachable from the current tile through pairs of
//        tiles that still share a live feature (live sharing only ever shrinks)
//   2  + at most one tile other than the current one may have exactly one live neighbour
//        (such a tile is entered once and can never be left: it is the last tile)
//   3  + parity: call a tile X "plain" if no tile shares two or more live features with it.
//        Every later move at a plain tile deletes exactly one of its features, so X takes
//        part in exactly live(X) more moves.  A tile other than the current one takes part
//        in an even number of later moves unless the walk ends on it; the current tile in an
//        odd number unless the walk ends on it.  So a plain tile with the wrong parity must
//        be the last tile, and two different tiles cannot both be last.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <ctime>
#include <vector>
using namespace std;

static int n, prune_level;
static vector<vector<int>> T;                 // features of each tile
struct Share { int y; uint16_t mx[16], my[16]; int cnt; };
static vector<vector<Share>> nb;              // for each tile: tiles that share a feature with it
struct Key { uint16_t m[31]; uint16_t pos; }; // 64 bytes
static Key *table_; static uint8_t *used_; static uint64_t mask_;
static uint64_t visited = 0; static double tlimit; static clock_t t0; static bool timedout = false;
static vector<int> path;

static inline uint64_t hashk(const Key &k) {
    const uint64_t *p = (const uint64_t *)&k; uint64_t h = 1469598103934665603ULL;
    for (int i = 0; i < 8; i++) { h ^= p[i]; h *= 0x9E3779B97F4A7C15ULL; h ^= h >> 31; }
    return h;
}
static inline bool known_dead(const Key &k) { uint64_t i = hashk(k) & mask_; return used_[i] && !memcmp(&table_[i], &k, sizeof(Key)); }
static inline void mark_dead(const Key &k) { uint64_t i = hashk(k) & mask_; used_[i] = 1; table_[i] = k; }

// number of live features shared by x and the neighbour described by e
static inline int live_shared(const Key &s, int x, const Share &e) {
    int c = 0;
    for (int i = 0; i < e.cnt; i++) if ((s.m[x] & e.mx[i]) && (s.m[e.y] & e.my[i])) c++;
    return c;
}
static bool dead_end(const Key &s) {
    int cur = s.pos;
    if (s.m[cur] == 0) return true;                               // would need a teleport
    if (prune_level >= 1) {
        uint32_t seen = 1u << cur; int st[32], sp = 0; st[sp++] = cur;
        while (sp) { int x = st[--sp]; for (auto &e : nb[x]) if (!(seen >> e.y & 1) && live_shared(s, x, e)) { seen |= 1u << e.y; st[sp++] = e.y; } }
        for (int i = 0; i < n; i++) if (s.m[i] && !(seen >> i & 1)) return true;
    }
    if (prune_level >= 2) {
        int last = -1;                                            // tile that is forced to be the last one
        for (int x = 0; x < n; x++) {
            if (!s.m[x]) continue;
            int nbrs = 0; bool plain = true;
            for (auto &e : nb[x]) { int c = live_shared(s, x, e); if (c) nbrs++; if (c >= 2) plain = false; }
            bool must_be_last = false;
            if (x != cur && nbrs == 1) must_be_last = true;
            if (prune_level >= 3 && plain) {
                int moves = __builtin_popcount(s.m[x]);
                if (x != cur && (moves & 1)) must_be_last = true;
                if (x == cur && !(moves & 1)) must_be_last = true;
            }
            if (must_be_last) { if (last >= 0 && last != x) return true; last = x; }
        }
    }
    return false;
}
static bool dfs(const Key &s) {
    visited++;
    if ((visited & 0xFFFFF) == 0 && (double)(clock() - t0) / CLOCKS_PER_SEC > tlimit) timedout = true;
    if (timedout) return false;
    int cur = s.pos;
    for (auto &e : nb[cur]) {
        uint16_t dx = 0, dy = 0;
        for (int i = 0; i < e.cnt; i++) if ((s.m[cur] & e.mx[i]) && (s.m[e.y] & e.my[i])) { dx |= e.mx[i]; dy |= e.my[i]; }
        if (!dx) continue;                                        // not a standard move
        Key t = s; t.m[cur] &= ~dx; t.m[e.y] &= ~dy; t.pos = e.y;
        bool empty = true; for (int i = 0; i < n; i++) if (t.m[i]) { empty = false; break; }
        path.push_back(e.y);
        if (empty) return true;
        if (!known_dead(t)) {
            if (!dead_end(t) && dfs(t)) return true;
            if (timedout) return false;
            mark_dead(t);
        }
        path.pop_back();
    }
    return false;
}
int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: bruteforce inst.txt time_limit_sec log2_slots prune_level\n"); return 2; }
    FILE *f = fopen(argv[1], "r"); tlimit = atof(argv[2]); int lg = atoi(argv[3]); prune_level = atoi(argv[4]);
    if (!f || fscanf(f, "%d", &n) != 1 || n > 31) return 2;
    T.resize(n);
    for (int i = 0; i < n; i++) { int k; if (fscanf(f, "%d", &k) != 1 || k > 16) return 2; T[i].resize(k); for (int j = 0; j < k; j++) if (fscanf(f, "%d", &T[i][j]) != 1) return 2; }
    nb.resize(n);
    for (int x = 0; x < n; x++) for (int y = 0; y < n; y++) if (x != y) {
        Share e; e.y = y; e.cnt = 0;
        for (size_t a = 0; a < T[x].size(); a++) for (size_t b = 0; b < T[y].size(); b++) if (T[x][a] == T[y][b]) { e.mx[e.cnt] = 1 << a; e.my[e.cnt] = 1 << b; e.cnt++; }
        if (e.cnt) nb[x].push_back(e);
    }
    uint64_t slots = 1ULL << lg; mask_ = slots - 1;
    table_ = (Key *)malloc(slots * sizeof(Key)); used_ = (uint8_t *)calloc(slots, 1);
    if (!table_ || !used_) { fprintf(stderr, "alloc failed\n"); return 2; }
    t0 = clock();
    Key s; memset(&s, 0, sizeof(Key));
    bool any = false;
    for (int i = 0; i < n; i++) { s.m[i] = (uint16_t)((1u << T[i].size()) - 1); if (s.m[i]) any = true; }
    if (!any) { printf("SOLVABLE moves=0\nwalk:\n"); return 0; }
    for (int st = 0; st < n; st++) {
        if (!s.m[st]) continue;
        Key k = s; k.pos = st;
        path.clear(); path.push_back(st);
        if (!dead_end(k) && dfs(k)) {
            printf("SOLVABLE moves=%zu visited=%llu time=%.1f\nwalk:", path.size() - 1, (unsigned long long)visited, (double)(clock() - t0) / CLOCKS_PER_SEC);
            for (int v : path) printf(" %d", v); printf("\n"); return 0;
        }
        if (timedout) { printf("UNDECIDED (time limit) start_tiles_done=%d visited=%llu time=%.1f\n", st, (unsigned long long)visited, (double)(clock() - t0) / CLOCKS_PER_SEC); return 0; }
    }
    printf("NOT SOLVABLE (search exhausted) visited=%llu time=%.1f\n", (unsigned long long)visited, (double)(clock() - t0) / CLOCKS_PER_SEC);
    return 0;
}
