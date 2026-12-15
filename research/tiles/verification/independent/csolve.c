/* C port of tiles_indep.solve (same rules, same DFS order, same prunings
 * P1 parity, P2 reachability, P3 leaves, same memo of dead states), written
 * to reach 6-vertex graphs.  Exact: the memo stores full states (128-bit
 * occurrence mask + current tile), not hashes.
 *
 * stdin:  n  then n lines: k f1 ... fk   (feature ids 0..63)
 * stdout: "YES t0 t1 ..."  or "NO", then "STATES <count>"
 * optional argv[1]: state limit (prints "LIMIT" if exceeded)
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define MAXN 40
typedef struct { uint64_t a, b; } key_t128;

static int n;
static uint64_t init_mask[MAXN];
static int occ[MAXN][64];           /* occurrence bit index of (tile, feature) */
static key_t128 *tab; static uint64_t cap, used;
static uint64_t states = 0, limit = 0; static int hit_limit = 0;
static int path[512]; static int plen = 0;

static inline uint64_t mix(uint64_t x){ x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL; x ^= x >> 27; x *= 0x94d049bb133111ebULL; x ^= x >> 31; return x; }
static inline uint64_t hsh(key_t128 k){ return mix(k.a + 0x9e3779b97f4a7c15ULL * mix(k.b + 1)); }

static int tab_has(key_t128 k){
    uint64_t i = hsh(k) & (cap - 1);
    while (tab[i].a | tab[i].b) { if (tab[i].a == k.a && tab[i].b == k.b) return 1; i = (i + 1) & (cap - 1); }
    return 0;
}
static void tab_raw_add(key_t128 k){
    uint64_t i = hsh(k) & (cap - 1);
    while (tab[i].a | tab[i].b) { if (tab[i].a == k.a && tab[i].b == k.b) return; i = (i + 1) & (cap - 1); }
    tab[i] = k; used++;
}
static void tab_add(key_t128 k){
    if ((used + 1) * 10 > cap * 6) {
        key_t128 *old = tab; uint64_t oc = cap;
        cap *= 2; tab = calloc(cap, sizeof(key_t128)); used = 0;
        if (!tab) { fprintf(stderr, "out of memory\n"); exit(2); }
        for (uint64_t i = 0; i < oc; i++) if (old[i].a | old[i].b) tab_raw_add(old[i]);
        free(old);
    }
    tab_raw_add(k);
}

static int prune(int cur, const uint64_t *m){
    uint64_t adj[MAXN];
    for (int i = 0; i < n; i++) adj[i] = 0;
    for (int i = 0; i < n; i++) { if (!m[i]) continue;
        for (int j = i + 1; j < n; j++) if (m[i] & m[j]) { adj[i] |= 1ULL << j; adj[j] |= 1ULL << i; } }
    uint64_t seen = 1ULL << cur, frontier = 1ULL << cur;
    while (frontier) { uint64_t nw = 0, f = frontier;
        while (f) { int i = __builtin_ctzll(f); nw |= adj[i]; f &= f - 1; }
        frontier = nw & ~seen; seen |= nw; }
    int leaves = 0;
    for (int i = 0; i < n; i++) if (m[i]) {
        if (!((seen >> i) & 1)) return 1;
        if (i != cur && (adj[i] & (adj[i] - 1)) == 0) { if (++leaves > 1) return 1; }
    }
    return 0;
}

/* key: bits 0..127 minus top 8 bits of b hold occurrences; top 8 bits of b hold cur+1 */
static int rec(int cur, const uint64_t *m, key_t128 occkey){
    int any = 0; for (int i = 0; i < n; i++) if (m[i]) { any = 1; break; }
    if (!any) return 1;
    if (!m[cur]) return 0;
    key_t128 k = occkey; k.b |= (uint64_t)(cur + 1) << 56;
    if (tab_has(k)) return 0;
    states++;
    if (limit && states > limit) { hit_limit = 1; return 0; }
    if (prune(cur, m)) { tab_add(k); return 0; }
    for (int y = 0; y < n; y++) {
        if (y == cur) continue;
        uint64_t c = m[cur] & m[y];
        if (!c) continue;
        uint64_t m2[MAXN]; memcpy(m2, m, sizeof(uint64_t) * n);
        m2[cur] &= ~c; m2[y] &= ~c;
        key_t128 k2 = occkey; uint64_t cc = c;
        while (cc) { int f = __builtin_ctzll(cc); cc &= cc - 1;
            int o1 = occ[cur][f], o2 = occ[y][f];
            if (o1 < 64) k2.a &= ~(1ULL << o1); else k2.b &= ~(1ULL << (o1 - 64));
            if (o2 < 64) k2.a &= ~(1ULL << o2); else k2.b &= ~(1ULL << (o2 - 64)); }
        path[plen++] = y;
        if (rec(y, m2, k2)) return 1;
        plen--;
        if (hit_limit) return 0;
    }
    tab_add(k);
    return 0;
}

int main(int argc, char **argv){
    if (argc > 1) limit = strtoull(argv[1], 0, 10);
    if (scanf("%d", &n) != 1 || n > MAXN) return 3;
    int tot = 0; key_t128 full = {0, 0};
    for (int i = 0; i < n; i++) { int k; if (scanf("%d", &k) != 1) return 3; init_mask[i] = 0;
        for (int j = 0; j < k; j++) { int f; if (scanf("%d", &f) != 1 || f < 0 || f > 63) return 3;
            if (init_mask[i] >> f & 1) return 3;
            init_mask[i] |= 1ULL << f; occ[i][f] = tot;
            if (tot < 64) full.a |= 1ULL << tot; else full.b |= 1ULL << (tot - 64);
            tot++; } }
    if (tot > 120) { fprintf(stderr, "instance too large\n"); return 3; }
    int any = 0; uint64_t x = 0;
    for (int i = 0; i < n; i++) { if (init_mask[i]) any = 1; x ^= init_mask[i]; }
    if (!any) { printf("YES%s\nSTATES 0\n", n ? " 0" : ""); return 0; }
    if (x) { printf("NO\nSTATES 0\n"); return 0; }
    cap = 1 << 16; tab = calloc(cap, sizeof(key_t128)); used = 0;
    for (int s = 0; s < n; s++) {
        if (!init_mask[s]) continue;
        plen = 0; path[plen++] = s;
        if (rec(s, init_mask, full)) {
            printf("YES"); for (int i = 0; i < plen; i++) printf(" %d", path[i]);
            printf("\nSTATES %llu\n", (unsigned long long)states); return 0;
        }
        if (hit_limit) { printf("LIMIT\nSTATES %llu\n", (unsigned long long)states); return 0; }
    }
    printf("NO\nSTATES %llu\n", (unsigned long long)states);
    return 0;
}
