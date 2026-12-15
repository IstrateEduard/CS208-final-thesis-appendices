"""Thin wrapper around the compiled exhaustive solver tiles/bruteforce.cpp.

Build once:   mkdir -p tiles/bin && g++ -O2 -std=c++17 -o tiles/bin/bruteforce tiles/bruteforce.cpp
"""
from __future__ import annotations

import os
import subprocess
import tempfile

from .game import Instance

BIN = os.path.join(os.path.dirname(os.path.abspath(__file__)), "bin", "bruteforce")


def solve_c(inst: Instance, time_limit: float = 60, log2_slots: int = 22, prune: int = 2):
    """Returns (answer, walk, info) with answer in {True, False, None (undecided)}."""
    assert inst.n <= 31 and all(len(t) <= 16 for t in inst.tiles)
    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as f:
        f.write(f"{inst.n}\n")
        for t in inst.tiles:
            ids = sorted(inst.fidx[x] for x in t)
            f.write(" ".join(map(str, [len(ids)] + ids)) + "\n")
        name = f.name
    try:
        out = subprocess.run([BIN, name, str(time_limit), str(log2_slots), str(prune)],
                             capture_output=True, text=True).stdout
    finally:
        os.unlink(name)
    first = out.split("\n")[0] if out else ""
    if first.startswith("SOLVABLE"):
        walk = [int(x) for x in out.split("walk:")[1].split()]
        return True, walk, first
    if first.startswith("NOT SOLVABLE"):
        return False, None, first
    return None, None, first
