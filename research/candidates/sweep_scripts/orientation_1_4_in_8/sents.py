import sys, re
f, a, b = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
t = open(f).read()
t2 = re.sub(r"-\n", "", t)
t2 = re.sub(r"\s*\n\s*", " ", t2)
sents = re.split(r"(?<=[.?!])\s+", t2)
for i in range(a, min(b, len(sents))):
    print(f"[{i}]", sents[i])
