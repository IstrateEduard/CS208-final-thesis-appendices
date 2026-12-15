"""Python wrapper for the C port of the exhaustive solver; every YES answer is
replayed by the Python referee before it is returned."""
import os, subprocess
from tiles_indep import Inst, replay

BIN = os.path.join(os.path.dirname(os.path.abspath(__file__)), "csolve")


def c_solve(inst, limit=0):
    """Returns (walk or None, states).  Raises RuntimeError on LIMIT."""
    assert len(inst.features) <= 64
    lines = [str(inst.n)]
    for t in inst.tiles:
        lines.append(" ".join([str(len(t))] + [str(inst.bit[f]) for f in sorted(t, key=repr)]))
    r = subprocess.run([BIN, str(limit)], input="\n".join(lines) + "\n", capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError("csolve failed: %s" % r.stderr)
    out = r.stdout.split("\n")
    states = int(out[1].split()[1])
    if out[0].startswith("LIMIT"):
        raise RuntimeError("state limit after %d states" % states)
    if out[0].startswith("NO"):
        return None, states
    seq = [int(x) for x in out[0].split()[1:]]
    ok, msg, _ = replay(inst, seq)
    assert ok, ("C walk rejected by referee", msg)
    return seq, states
