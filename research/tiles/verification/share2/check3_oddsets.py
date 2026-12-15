"""Check 3 (support for Lemma 2): all achievable sets of odd tiles of one gadget, per activity
pattern X of its three ports (exhaustive over the 3^6 internal states, degrees from the definition)."""
import my_search
T = my_search.gadget_table()
fmt = lambda s: "{" + ", ".join(sorted(f"{t[1]}_{t[2] if isinstance(t[2], int) else str(t[2][0]) + str(t[2][1])}" for t in s)) + "}"
allsizes = set()
for X, S in sorted(T.items()):
    sizes = sorted(set(len(s) for s in S)); allsizes |= set(sizes)
    side = lambda s, kinds: sum(1 for t in s if t[1] in kinds)
    # in every achievable odd set: (#odd among P,U) = (#odd among Q,W) mod 2 ; Z never odd
    assert all((side(s, 'PU') - side(s, 'QW')) % 2 == 0 for s in S)
    assert all(side(s, 'Z') == 0 for s in S)
    small = [fmt(s) for s in S if len(s) <= 2]
    print(f"X={X} s_v={sum(X)}  sizes of achievable odd sets: {sizes}   odd sets with <= 2 tiles: {sorted(small)}")
    if sum(X) % 2:
        assert min(sizes) == 2
        assert all(side(s, 'PU') % 2 == 1 and side(s, 'QW') % 2 == 1 for s in S if len(s) == 2)
print("all sizes even:", all(k % 2 == 0 for k in allsizes), "; Z never odd; odd s_v always costs >= 2 odd tiles (one on each side)")
