"""Independent re-implementation used by the Section 6.2 / Theorem 1 referee.

Nothing here imports tiles/ . Rules, construction and walk are re-typed from the
TEXT of research/tiles/tiles_np_complete.md (Sections 1, 5, 6.2), so that the
project code (tiles/game.py, tiles/reduction_v2.py) can be compared against it.
"""
from __future__ import annotations


def E(u, v):
    return ("f", (u, v) if u < v else (v, u))


def build(n, edges):
    """Section 5. Returns dict name -> set of features. Names ('A',v), ('B',v), ('C',v)."""
    tiles = {}
    for v in range(n):
        fs = {E(u, w) for (u, w) in edges if v in (u, w)}
        tiles[("A", v)] = {("a", v), ("c", v)} | fs
        tiles[("B", v)] = {("a", v), ("d", v)} | fs
        tiles[("C", v)] = {("c", v), ("d", v)}
    return tiles


def walk62(trail):
    """Section 6.2, typed from the note. Returns list of (tile, phase, info).

    trail = [v_1, ..., v_k]; edge e_j = v_j v_{j+1} (indices mod k).
    The first entry is the start tile (phase 'start').
    """
    k = len(trail)
    v1 = trail[0]
    out = [(("A", v1), "start", None)]
    for j in range(k):                               # 1. A-round
        out.append((("A", trail[(j + 1) % k]), "A-round", j))
    out.append((("C", v1), "cross1", None))          # 2. crossing
    out.append((("B", v1), "cross2", None))
    seen = {v1}
    for j in range(k):                               # 3. B-round with detours
        w = trail[(j + 1) % k]
        out.append((("B", w), "B-round", j))
        if w != v1 and w not in seen:
            seen.add(w)
            out.append((("C", w), "detour1", w))
            out.append((("A", w), "detour2", w))
            out.append((("B", w), "detour3", w))
    out.append((("A", v1), "last", None))            # 4. last move
    return out


def play(tiles, steps, check=None):
    """Referee with Python sets. steps = list of tile names (first = start).

    Returns (ok, message, log) where log[i] = (src, dst, deleted_set).
    `check(i, src, dst, deleted, board)` may raise AssertionError.
    """
    board = {t: set(fs) for t, fs in tiles.items()}
    log = []
    for i in range(1, len(steps)):
        x, y = steps[i - 1], steps[i]
        if x == y:
            return False, f"move {i}: same tile {x}", log
        common = board[x] & board[y]
        if not common:
            return False, f"move {i}: {x}->{y} shares no live feature (teleport)", log
        board[x] -= common
        board[y] -= common
        log.append((x, y, common))
        if check is not None:
            check(i, x, y, common, board)
    left = {t: fs for t, fs in board.items() if fs}
    if left:
        return False, f"features remain on {len(left)} tiles, e.g. {next(iter(left.items()))}", log
    return True, "ok", log


def play_with_note_claims(n, edges, trail):
    """Play walk62 and assert, move by move, the deletion sets CLAIMED in Section 6.2."""
    tiles = build(n, edges)
    k = len(trail)
    H = {E(trail[j], trail[(j + 1) % k]) for j in range(k)}
    assert len(H) == k, "trail repeats an edge"
    eset = {E(u, w) for (u, w) in edges}
    assert H <= eset, "trail uses a non-edge"
    assert set(trail) == set(range(n)), "trail not spanning"
    inc = {v: {E(u, w) for (u, w) in edges if v in (u, w)} for v in range(n)}
    w62 = walk62(trail)
    names = [t for t, _, _ in w62]
    v1 = trail[0]
    usedB = set()
    state = {"after_A_checked": False}

    def check(i, x, y, deleted, board):
        _, phase, info = w62[i]
        if phase == "A-round":
            exp = {E(trail[info], trail[(info + 1) % k])}
            if info == k - 1:  # claim: state after the A-round
                for v in range(n):
                    assert board[("A", v)] == {("a", v), ("c", v)} | (inc[v] - H), ("after A-round", v)
                    assert board[("B", v)] == tiles[("B", v)] and board[("C", v)] == tiles[("C", v)]
                state["after_A_checked"] = True
        elif phase == "cross1":
            exp = {("c", v1)}
        elif phase == "cross2":
            exp = {("d", v1)}
        elif phase == "B-round":
            exp = {E(trail[info], trail[(info + 1) % k])}
            usedB.add(next(iter(exp)))
        elif phase == "detour1":
            exp = {("d", info)}
        elif phase == "detour2":
            exp = {("c", info)}
        elif phase == "detour3":
            exp = {("a", info)} | (inc[info] - H)
        elif phase == "last":
            exp = {("a", v1)} | (inc[v1] - H)
        assert deleted == exp, (i, phase, x, y, deleted, exp)
        if phase == "cross2":
            assert not board[("C", v1)]
        if phase == "detour3":
            assert not board[("A", info)] and not board[("C", info)]
            assert board[("B", info)] == (inc[info] & H) - usedB, ("B_w after detour", info)
        if phase == "B-round" and info == k - 1:  # claim: state when the B-round ends
            for w in range(n):
                if w != v1:
                    assert not board[("B", w)] and not board[("A", w)] and not board[("C", w)]
            assert board[("B", v1)] == {("a", v1)} | (inc[v1] - H) == board[("A", v1)]

    ok, msg, log = play(tiles, names, check)
    assert state["after_A_checked"]
    return ok, msg, log, w62
