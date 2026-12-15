"""The local lemma for Water Walk tiles, checked by exhaustive search.

For each arm length L and each orientation of the tile, list every local picture
(see checker/waterwalk_local.py for the exact definition) and compare with the three
intended straight paths.

Run from the project folder:   python3 -m checker.experiments.waterwalk_local_lemma
"""

import sys
from collections import Counter
from itertools import combinations

from ..metacell import SIDES
from ..waterwalk_local import canonical_picture, describe, local_pictures


def analyse(L, closed, out):
    counters = {}
    pictures = local_pictures(L, closed, counters)
    open_sides = [s for s in SIDES if s != closed]
    intended = {canonical_picture(L, closed, a, b): (a, b) for a, b in combinations(open_sides, 2)}
    by_pair = Counter()
    multi_path = 0
    for pic in pictures:
        paths = describe(pic, L)
        if len(paths) != 1:
            multi_path += 1
        for a, b, _ in paths:
            by_pair[tuple(sorted((a, b)))] += 1
    exactly_intended = set(pictures) == set(intended) and len(pictures) == len(intended)
    pair_text = ', '.join(f'{a}{b}: {n}' for (a, b), n in sorted(by_pair.items()))
    print(f'L={L} closed={closed}: {len(pictures)} local pictures ({pair_text}); '
          f'pictures with more than one path: {multi_path}; '
          f'exactly the 3 intended paths: {"YES" if exactly_intended else "no"}; '
          f'search nodes {counters["nodes"]}, complete assignments checked {counters["leaves"]}', file=out)
    out.flush()
    return exactly_intended, pictures


if __name__ == '__main__':
    out = sys.stdout
    print('Local pictures of one Water Walk tile (exhaustive search).', file=out)
    print('Pairs are the two sides through which a path enters and leaves, e.g. NS = north and south.', file=out)
    print(file=out)
    summary = {}
    lengths = [int(x) for x in sys.argv[1].split(',')] if len(sys.argv) > 1 else [1, 2, 3, 4]
    for L in lengths:
        results = [analyse(L, closed, out)[0] for closed in SIDES]
        summary[L] = all(results)
    print(file=out)
    for L, ok in summary.items():
        print(f'arm length {L} (tile {2 * L + 3}x{2 * L + 3}, clue {2 * L + 1}): '
              + ('LOCALLY UNIQUE: every local picture is one of the 3 intended paths' if ok
                 else 'not locally unique'), file=out)
