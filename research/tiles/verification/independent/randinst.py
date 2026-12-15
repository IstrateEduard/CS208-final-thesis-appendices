"""Random small Tiles instances with every feature on an even number of tiles."""
import random


def random_instance(rng, nmin=3, nmax=7, mmin=2, mmax=8, allow_empty=False):
    n = rng.randint(nmin, nmax)
    m = rng.randint(mmin, mmax)
    feats = list(range(m))
    while True:
        dup = rng.random() < 0.3          # sometimes force two equal tiles
        base = n - 1 if dup else n
        style = rng.random()
        tiles = [set() for _ in range(base)]
        if style < 0.4:
            # each feature on a random even number of tiles
            for f in feats:
                k = rng.choice([2, 2, 2, 4, 4, 6])
                k = min(k, base - (base % 2))
                for i in rng.sample(range(base), k):
                    tiles[i].add(f)
        else:
            # dense random tiles, then repair parity
            p = rng.choice([0.3, 0.5, 0.7])
            for i in range(base):
                for f in feats:
                    if rng.random() < p:
                        tiles[i].add(f)
        if dup:
            src = rng.randrange(base)
            tiles.append(set(tiles[src]))     # a copy; parity of its features flips
            others = [i for i in range(len(tiles)) if i != src and i != len(tiles) - 1]
        else:
            others = list(range(len(tiles)))
        # repair parity by toggling on tiles that are not part of the duplicate pair
        for f in feats:
            cnt = sum(1 for t in tiles if f in t)
            if cnt % 2 == 1:
                i = rng.choice(others)
                tiles[i] ^= {f}
        # every feature must actually occur (so the instance has m features)
        used = set().union(*tiles)
        if len(used) != m:
            continue
        if not allow_empty and any(len(t) == 0 for t in tiles):
            continue
        order = list(range(len(tiles)))
        rng.shuffle(order)
        return [frozenset(tiles[i]) for i in order]
