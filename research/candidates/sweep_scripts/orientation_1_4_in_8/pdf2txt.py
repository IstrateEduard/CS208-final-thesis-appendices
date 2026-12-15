import sys, pypdf
src, dst = sys.argv[1], sys.argv[2]
r = pypdf.PdfReader(src)
out = []
for i, p in enumerate(r.pages):
    try:
        out.append(f"\n=====PAGE {i+1}=====\n" + (p.extract_text() or ""))
    except Exception as e:
        out.append(f"\n=====PAGE {i+1} ERR {e}=====\n")
open(dst, "w").write("".join(out))
print(dst, len(r.pages), "pages")
