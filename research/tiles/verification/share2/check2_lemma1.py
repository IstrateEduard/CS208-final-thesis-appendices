"""Check 2: Section 2 (states) and Lemma 1, for ONE gadget.

External links are modelled exactly: the gadget v=0 is the centre of a star with d leaves
(d = 0..3, every subset of used ports), built by my own builder; the leaf gadgets keep all
their internal links riding (their state does not influence the partners of the centre's tiles,
which is itself verified in check2b by random sampling on whole instances).

For every used-port set S, every state of the 6 internal links (3^6) and every state of the
external links (3^|S|) we compute, DIRECTLY FROM THE DEFINITION (number of distinct partners
p_f(X) over the features f of X), the degree of each of the 15 centre tiles, and compare with
the formulas of Lemma 1.  We also record every coincidence of partners.
"""
import itertools, collections
from my_gadget import build, matchings, IJ

def name_state_internal(f, m):
    """Classify a matching of an internal link as ride / a / b following the text of Section 2."""
    kind, v, i, j = f
    P = lambda k: (v, 'P', k); Q = lambda k: (v, 'Q', k)
    U, W = (v, 'U', (i, j)), (v, 'W', (i, j))
    m = set(m)
    if kind == 'al':
        table = {'ride': {frozenset((P(i), U)), frozenset((W, Q(j)))},
                 'a': {frozenset((P(i), W)), frozenset((U, Q(j)))},
                 'b': {frozenset((P(i), Q(j))), frozenset((U, W))}}
    else:
        table = {'ride': {frozenset((U, P(j))), frozenset((Q(i), W))},
                 'a': {frozenset((U, Q(i))), frozenset((P(j), W))},
                 'b': {frozenset((U, W)), frozenset((P(j), Q(i)))}}
    hits = [s for s, mm in table.items() if mm == m]
    assert len(hits) == 1, (f, m)
    return hits[0]

total = 0
bad = 0
coincidences = collections.Counter()
for used in [(), (1,), (2,), (3,), (1, 2), (1, 3), (2, 3), (1, 2, 3)]:
    d = len(used)
    edges = [(0, leaf) for leaf in range(1, d + 1)]
    port = {}
    for leaf, k in zip(range(1, d + 1), used):
        port[(0, leaf)] = k
        port[(leaf, 0)] = 1
    feat, tiles, port = build(d + 1, edges, port)
    centre = [t for t in tiles if t[0] == 0]
    assert len(centre) == 15
    # the three states of each link are ALL perfect matchings of its 4 tiles
    internal = [('al', 0) + ij for ij in IJ] + [('be', 0) + ij for ij in IJ]
    ms_int = {}
    for f in internal:
        ms = list(matchings(feat[f]))
        assert len(ms) == 3
        ms_int[f] = {name_state_internal(f, m): m for m in ms}
        assert set(ms_int[f]) == {'ride', 'a', 'b'}
    ext = [('x', 0, leaf) for leaf in range(1, d + 1)]
    ms_ext = {}
    for f, k in zip(ext, used):
        ms = list(matchings(feat[f]))
        assert len(ms) == 3
        ride = {frozenset(((0, 'P', k), (0, 'Q', k))), frozenset(((f[2], 'P', 1), (f[2], 'Q', 1)))}
        lab = {}
        for m in ms:
            if set(m) == ride:
                lab['ride'] = m
            else:
                # both tiles of u paired with tiles of v
                assert all(len({t[0] for t in p}) == 2 for p in m)
                lab['PP' if frozenset(((0, 'P', k), (f[2], 'P', 1))) in m else 'PQ'] = m
        assert set(lab) == {'ride', 'PP', 'PQ'}
        ms_ext[f] = lab
    # private features: unique matching
    private = [f for f in feat if len(feat[f]) == 2 and f[1] == 0]
    for st_int in itertools.product(['ride', 'a', 'b'], repeat=6):
        sI = dict(zip(internal, st_int))
        for st_ext in itertools.product(['ride', 'PP', 'PQ'], repeat=d):
            sE = dict(zip(ext, st_ext))
            partners = {t: {} for t in centre}
            for f in private:
                a, b = feat[f]
                partners[a][f] = b; partners[b][f] = a
            for f in internal:
                for p in ms_int[f][sI[f]]:
                    a, b = tuple(p)
                    partners[a][f] = b; partners[b][f] = a
            for f in ext:
                for p in ms_ext[f][sE[f]]:
                    a, b = tuple(p)
                    if a in partners: partners[a][f] = b
                    if b in partners: partners[b][f] = a
            for t in centre:
                assert set(partners[t]) == tiles[t]
            A = {ij: int(sI[('al', 0) + ij] != 'ride') for ij in IJ}
            B = {ij: int(sI[('be', 0) + ij] != 'ride') for ij in IJ}
            m_ = {ij: int(sI[('al', 0) + ij] == 'b' and sI[('be', 0) + ij] == 'b') for ij in IJ}
            X = {k: 0 for k in (1, 2, 3)}
            for f, k in zip(ext, used):
                X[k] = int(sE[f] != 'ride')
            formula = {}
            for k in (1, 2, 3):
                formula[(0, 'Z', k)] = 2
            for ij in IJ:
                formula[(0, 'U', ij)] = formula[(0, 'W', ij)] = 2 + A[ij] + B[ij] - m_[ij]
            formula[(0, 'P', 1)] = 4 + X[1] + A[(1, 2)] + A[(1, 3)]
            formula[(0, 'Q', 1)] = 4 + X[1] + B[(1, 2)] + B[(1, 3)]
            formula[(0, 'P', 2)] = 4 + X[2] + B[(1, 2)] + A[(2, 3)]
            formula[(0, 'Q', 2)] = 4 + X[2] + A[(1, 2)] + B[(2, 3)]
            formula[(0, 'P', 3)] = 4 + X[3] + B[(1, 3)] + B[(2, 3)]
            formula[(0, 'Q', 3)] = 4 + X[3] + A[(1, 3)] + A[(2, 3)]
            total += 1
            for t in centre:
                deg = len(set(partners[t].values()))
                if deg != formula[t]:
                    bad += 1
                    if bad < 10: print("MISMATCH", used, sI, sE, t, deg, formula[t])
                # coincidences: two features with the same partner
                byp = collections.defaultdict(list)
                for f, y in partners[t].items():
                    byp[y].append(f[0])
                for y, fs in byp.items():
                    if len(fs) > 1:
                        coincidences[(t[1], y[1] if y[0] == 0 else 'ext', tuple(sorted(fs)))] += 1
                    assert len(fs) <= 2
print("configurations checked:", total, " (expected", sum(3**6 * 3**d * c for d, c in [(0,1),(1,3),(2,3),(3,1)]), ")")
print("degree mismatches with Lemma 1:", bad)
print("kinds of coincidences of partners (tile kind, partner kind, the two features):")
for k, c in sorted(coincidences.items()):
    print("  ", k, c)
