"""Round 3, lens "text" (second attempt): ten more planted changes to bookworm/fast.py, mostly
"dropped cases", to see which of fast_unit.py, smoke.py, exhaustive_small.py notice them.
usage: python3 text_mutation_make2.py <project bookworm dir> <scratch dir>; then
       text_mutation_run_one.sh <scratch dir>/<name> for each name printed
"""
import os, shutil, sys
src, dst = sys.argv[1], sys.argv[2]
MUT = {
 "D4_dropped_eq_hi": [("        if x == t4:\n            return 1\n", "")],
 "D5_dropped_r2": [("    if r >= 2:\n        return 2\n", "")],
 "D6_dropped_hi_plus1": [("            starts.add(hi - dlo + 1)\n", "")],
 "D7_dropped_lo_start": [("            starts.add(lo - dhi)\n", "")],
 "D8_dropped_hi_start": [("            starts.add(hi - dlo)\n", "")],
 "D9_dropped_lt": [("        if x < t1:\n            return 0\n", "")],
 "D10_dropped_gt": [("        if x > t4:\n            return 0\n", "")],
 "D11_dropped_level1_none": [("if not (level == 1 and val is None)]", "if True]")],
 "O4_offbyone_bottom": [("                x = k0 + dlo if lo is None else max(lo, k0 + dlo)", "                x = k0 + dlo + 1 if lo is None else max(lo, k0 + dlo + 1)")],
 "W5_sign_of_sum_cell": [("SIGN = (1, 1, -1) ", "SIGN = (1, 1, 1)  ")],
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
