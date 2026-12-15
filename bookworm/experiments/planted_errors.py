"""Experiment 5: do the test scripts notice a deliberately planted error?

For each change listed below, a scratch copy of the folder bookworm/ is made, ONE small change
(one or two neighbouring lines) is applied to its fast.py, and three scripts are run in the copy:
    tests/fast_unit.py   tests/smoke.py   experiments/exhaustive_small.py
A change counts as noticed by a script if the script stops with an error or prints a line
with MISMATCH.  The project's own files are not touched.

20 of the changes (names starting with W, O, D) were designed by the round-3 referee
(research/bookworm/verification/round3/text_mutation_make.py and text_mutation_make2.py);
A1 and A2 are the author's.  Each of these 22 changes makes fast.py wrong on some instance: a
wrong answer or a wrong filling, and for D11 a crash (a round-4 referee confirmed this for
all 22).  C3a and C3b replace the cap 2 by 3 in one place; they change no answer (any cap of
at least 2 is correct) and are listed for information.  M0 is the unchanged program.

usage: python3 bookworm/experiments/planted_errors.py [parallel jobs = 4]
"""
import os, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))          # .../bookworm
JOBS = int(sys.argv[1]) if len(sys.argv) > 1 else 4

# name: (what is changed, [(old text, new text)], changes answers?)
CHANGES = {
    "M0": ("nothing (control)", [], False),
    "W1": ("wrong sign in lift (hi - dlo)",
           [("            starts.add(hi - dlo)\n            starts.add(hi - dlo + 1)",
             "            starts.add(hi + dlo)\n            starts.add(hi + dlo + 1)")], True),
    "W2": ("wrong sign in capped_hits (lo - dhi)", [("        t1 = lo - dhi", "        t1 = lo + dhi")], True),
    "W3": ("wrong sign in capped_hits (hi - dlo)", [("        t4 = hi - dlo", "        t4 = hi + dlo")], True),
    "W4": ("wrong sign in lift (lo - dhi)",
           [("            starts.add(lo - dhi)\n            starts.add(lo - dhi + 1)",
             "            starts.add(lo + dhi)\n            starts.add(lo + dhi + 1)")], True),
    "W5": ("sign of the sum cell", [("SIGN = (1, 1, -1) ", "SIGN = (1, 1, 1)  ")], True),
    "O1": ("off by one in the four special values",
           [("special = {-1: (1, 0), 0: (0, 0), n - 1: (1, 1), n: (0, 1)}",
             "special = {-1: (1, 0), 0: (0, 0), n: (1, 1), n + 1: (0, 1)}")], True),
    "O2": ("off by one in capped_hits (lower end)",
           [("        if x < t1:\n            return 0\n        if x == t1:",
             "        if x <= t1:\n            return 0\n        if x == t1 + 1:")], True),
    "O3": ("off by one in solve_fast (upper end of the reachable interval)",
           [("                top = k0 + dhi if hi is None else min(hi, k0 + dhi)",
             "                top = k0 + dhi - 1 if hi is None else min(hi, k0 + dhi - 1)")], True),
    "O4": ("off by one in solve_fast (lower end of the reachable interval)",
           [("                x = k0 + dlo if lo is None else max(lo, k0 + dlo)",
             "                x = k0 + dlo + 1 if lo is None else max(lo, k0 + dlo + 1)")], True),
    "D1": ("capped_hits: case x = lo - dhi dropped", [("        if x == t1:\n            return 1\n", "")], True),
    "D2": ("capped_hits: case r = 1 dropped",
           [("    if r == 1 and (lo is None or hi is None or lo < hi):\n        return 2\n", "")], True),
    "D3": ("lift: cut point lo - dhi + 1 dropped", [("            starts.add(lo - dhi + 1)\n", "")], True),
    "D4": ("capped_hits: case x = hi - dlo dropped", [("        if x == t4:\n            return 1\n", "")], True),
    "D5": ("capped_hits: case r >= 2 dropped", [("    if r >= 2:\n        return 2\n", "")], True),
    "D6": ("lift: cut point hi - dlo + 1 dropped", [("            starts.add(hi - dlo + 1)\n", "")], True),
    "D7": ("lift: cut point lo - dhi dropped", [("            starts.add(lo - dhi)\n", "")], True),
    "D8": ("lift: cut point hi - dlo dropped", [("            starts.add(hi - dlo)\n", "")], True),
    "D9": ("capped_hits: case x < lo - dhi dropped", [("        if x < t1:\n            return 0\n", "")], True),
    "D10": ("capped_hits: case x > hi - dlo dropped", [("        if x > t4:\n            return 0\n", "")], True),
    "D11": ("lift: 'no carry pair' is counted at level 1", [("if not (level == 1 and val is None)]", "if True]")], True),
    "A1": ("capped_hits: single hit one place too high",
           [("        if x == t1:\n            return 1", "        if x == t1 + 1:\n            return 1")], True),
    "A2": ("capped_hits: r = 1 always counted as two hits",
           [("    if r == 1 and (lo is None or hi is None or lo < hi):\n        return 2\n", "    if r == 1:\n        return 2\n")], True),
    "C3a": ("cap 3 instead of 2 in lift (changes no answer)",
            [("counts[val] = min(CAP, counts.get(val, 0) + c)", "counts[val] = min(3, counts.get(val, 0) + c)")], False),
    "C3b": ("cap 3 instead of 2 in apply (changes no answer)",
            [("                    new[nxt] = min(CAP, new.get(nxt, 0) + count * c)",
              "                    new[nxt] = min(3, new.get(nxt, 0) + count * c)")], False),
}
SCRIPTS = (("fast_unit.py", os.path.join("bookworm", "tests", "fast_unit.py"), "ALL PASS"),
           ("smoke.py", os.path.join("bookworm", "tests", "smoke.py"), "ALL PASS"),
           ("exhaustive_small.py", os.path.join("bookworm", "experiments", "exhaustive_small.py"),
            "total mismatches of the two algorithms of the note: 0"))


def run_one(name):
    what, edits, _ = CHANGES[name]
    with tempfile.TemporaryDirectory() as tmp:
        shutil.copytree(HERE, os.path.join(tmp, "bookworm"), ignore=shutil.ignore_patterns("__pycache__"))
        path = os.path.join(tmp, "bookworm", "fast.py")
        text = open(path, encoding="utf-8").read()
        for old, new in edits:
            assert text.count(old) == 1, (name, old)
            text = text.replace(old, new)
        open(path, "w", encoding="utf-8").write(text)
        verdicts = []
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
        for _, script, pass_mark in SCRIPTS:
            r = subprocess.run([sys.executable, "-B", script], cwd=tmp, capture_output=True, text=True, env=env)
            out = r.stdout + r.stderr
            if r.returncode != 0:
                verdicts.append("noticed (stops)")
            elif "MISMATCH" in out:
                verdicts.append(f"noticed ({out.count('MISMATCH')} lines)")
            elif pass_mark in out:
                verdicts.append("NOT noticed")
            else:
                verdicts.append("unclear")
        return name, verdicts


if __name__ == "__main__":
    with ThreadPoolExecutor(max_workers=JOBS) as pool:
        results = dict(pool.map(run_one, CHANGES))
    width = max(len(v[0]) for v in CHANGES.values())
    print(f"{'':4s} {'change to fast.py':{width}s} | " + " | ".join(f"{s[0]:19s}" for s in SCRIPTS))
    for name, (what, _, _) in CHANGES.items():
        print(f"{name:4s} {what:{width}s} | " + " | ".join(f"{v:19s}" for v in results[name]))
    real = [n for n, v in CHANGES.items() if v[2]]
    noticed = lambda n, i: results[n][i].startswith("noticed")
    print()
    print(f"changes that make the program wrong: {len(real)}")
    for i, (label, _, _) in enumerate(SCRIPTS):
        missed = [n for n in real if not noticed(n, i)]
        print(f"  noticed by {label:19s}: {len(real) - len(missed):2d} of {len(real)}   missed: {', '.join(missed) if missed else 'none'}")
    by_none = [n for n in real if not any(noticed(n, i) for i in range(len(SCRIPTS)))]
    by_all = [n for n in real if all(noticed(n, i) for i in range(len(SCRIPTS)))]
    print(f"  noticed by at least one script: {len(real) - len(by_none)} of {len(real)}   by all three: {len(by_all)}")
    control_ok = all(v == "NOT noticed" for v in results["M0"])
    print(f"control (unchanged program) passes all three scripts: {control_ok}")
    unclear = [n for n in CHANGES if "unclear" in results[n]]
    print(f"unclear results: {', '.join(unclear) if unclear else 'none'}")
