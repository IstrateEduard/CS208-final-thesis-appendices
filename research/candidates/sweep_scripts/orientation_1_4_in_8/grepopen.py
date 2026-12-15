import sys, re
for f in sys.argv[1:]:
    t = open(f).read()
    t2 = re.sub(r"-\n", "", t)
    t2 = re.sub(r"\s*\n\s*", " ", t2)
    sents = re.split(r"(?<=[.?!])\s+", t2)
    print("=" * 30, f, len(t))
    for i, s in enumerate(sents):
        if re.search(r"\bopen\b|unknown|remains to|leave|left as|conjecture|we do not know|unresolved|future work|interesting to|unclear|polynomial[- ]time algorithm", s, re.I) and len(s) < 900:
            print(f"[{i}]", s.strip())
