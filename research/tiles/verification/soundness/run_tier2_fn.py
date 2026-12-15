import os, subprocess
HERE = os.path.dirname(os.path.abspath(__file__))
def run(n, edges):
    inp = f"{n} {len(edges)}\n" + "".join(f"{u} {v}\n" for u, v in edges)
    out = subprocess.run([os.path.join(HERE, "matchenum")], input=inp, capture_output=True, text=True).stdout.strip().split("\n")[-1]
    d = dict(kv.split("=") for kv in out.split())
    return int(d["assignments"]), int(d["euler_feasible_P"]), int(d["violating_6.1"])
