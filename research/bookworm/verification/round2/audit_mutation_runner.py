"""Mutation test runner (round 2 audit).  Each folder under audit_mutants/ holds a copy of bookworm/
with ONE deliberate change (M0_control is unchanged).  Every experiment of the project is run
on every copy; the time until the first line that reports a problem is recorded.
usage: python3 -B research/bookworm/verification/round2/audit_mutation_runner.py [N_crosscheck=2000] [N_fast=400]
"""
import os, sys, subprocess, time, re, concurrent.futures
HERE = os.path.dirname(os.path.abspath(__file__))
MUT = os.path.join(HERE, "audit_mutants")
NC = sys.argv[1] if len(sys.argv) > 1 else "2000"
NF = sys.argv[2] if len(sys.argv) > 2 else "400"
EXPERIMENTS = [
    ("smoke", ["bookworm/tests/smoke.py"]),
    ("fast_unit", ["bookworm/tests/fast_unit.py"]),
    ("exhaustive_small", ["bookworm/experiments/exhaustive_small.py"]),
    (f"crosscheck {NC} 1", ["bookworm/experiments/crosscheck.py", NC, "1"]),
    (f"crosscheck {NC} 7 planted", ["bookworm/experiments/crosscheck.py", NC, "7", "planted"]),
    (f"fast_crosscheck {NF} 3", ["bookworm/experiments/fast_crosscheck.py", NF, "3"]),
]
BAD = re.compile(r"MISMATCH|BAD FILLING|PROBLEM|Traceback|Error")
TOTAL = re.compile(r"total (?:mismatches of the two algorithms of the note|problems): (\d+)")

def run(name, label, args):
    cwd = os.path.join(MUT, name)
    t0 = time.time()
    p = subprocess.Popen([sys.executable, "-B", "-u"] + args, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    first = None; nonzero_total = None; lines = 0
    for line in p.stdout:
        lines += 1
        if first is None and BAD.search(line):
            first = (time.time() - t0, line.strip()[:150])
            p.kill(); break
        m = TOTAL.search(line)
        if m and int(m.group(1)) != 0:
            nonzero_total = (time.time() - t0, line.strip()[:150])
    p.wait()
    dt = time.time() - t0
    if first:
        return f"{name:28s} | {label:28s} | DETECTED after {first[0]:6.1f}s | {first[1]}"
    if nonzero_total:
        return f"{name:28s} | {label:28s} | DETECTED (non-zero total only) after {nonzero_total[0]:6.1f}s | {nonzero_total[1]}"
    if p.returncode != 0:
        return f"{name:28s} | {label:28s} | DETECTED (exit code {p.returncode}) after {dt:6.1f}s"
    return f"{name:28s} | {label:28s} | not detected (ran to the end, {dt:6.1f}s, {lines} lines)"

def run_all(name):
    return [run(name, label, args) for label, args in EXPERIMENTS]

names = sorted(os.listdir(MUT))
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
    for res in ex.map(run_all, names):
        for r in res:
            print(r, flush=True)
        print(flush=True)
