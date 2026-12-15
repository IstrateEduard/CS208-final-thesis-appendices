import os, shutil, sys
src, dst = sys.argv[1], sys.argv[2]
MUT = {
 "M0_control": [],
 "W1_sign_lift_hi": [("            starts.add(hi - dlo)\n            starts.add(hi - dlo + 1)", "            starts.add(hi + dlo)\n            starts.add(hi + dlo + 1)")],
 "W2_sign_hits_lo": [("        t1 = lo - dhi", "        t1 = lo + dhi")],
 "W3_sign_hits_hi": [("        t4 = hi - dlo", "        t4 = hi + dlo")],
 "W4_sign_lift_lo": [("            starts.add(lo - dhi)\n            starts.add(lo - dhi + 1)", "            starts.add(lo + dhi)\n            starts.add(lo + dhi + 1)")],
 "O1_offbyone_base": [("special = {-1: (1, 0), 0: (0, 0), n - 1: (1, 1), n: (0, 1)}", "special = {-1: (1, 0), 0: (0, 0), n: (1, 1), n + 1: (0, 1)}")],
 "O2_offbyone_hits": [("        if x < t1:\n            return 0\n        if x == t1:", "        if x <= t1:\n            return 0\n        if x == t1 + 1:")],
 "O3_offbyone_top": [("                top = k0 + dhi if hi is None else min(hi, k0 + dhi)", "                top = k0 + dhi - 1 if hi is None else min(hi, k0 + dhi - 1)")],
 "D1_dropped_eq_lo": [("        if x == t1:\n            return 1\n", "")],
 "D2_dropped_r1": [("    if r == 1 and (lo is None or hi is None or lo < hi):\n        return 2\n", "")],
 "D3_dropped_plus1": [("            starts.add(lo - dhi + 1)\n", "")],
 "C3_cap3": [("counts[val] = min(CAP, counts.get(val, 0) + c)", "counts[val] = min(3, counts.get(val, 0) + c)")],
}
for name, edits in MUT.items():
    d = os.path.join(dst, name)
    shutil.copytree(src, os.path.join(d, "bookworm"), ignore=shutil.ignore_patterns("__pycache__"))
    p = os.path.join(d, "bookworm", "fast.py")
    t = open(p).read()
    for old, new in edits:
        assert t.count(old) == 1, (name, old)
        t = t.replace(old, new)
    open(p, "w").write(t)
print("\n".join(MUT))
