import sys, re, urllib.request, urllib.parse, xml.etree.ElementTree as ET, time
q = sys.argv[1]; n = sys.argv[2] if len(sys.argv) > 2 else "40"
url = "https://export.arxiv.org/api/query?" + urllib.parse.urlencode({"search_query": q, "max_results": n, "sortBy": "submittedDate", "sortOrder": "descending"})
req = urllib.request.Request(url, headers={"User-Agent": "research-client/1.0"})
data = urllib.request.urlopen(req, timeout=60).read()
root = ET.fromstring(data)
ns = {"a": "http://www.w3.org/2005/Atom"}
for e in root.findall("a:entry", ns):
    idv = e.find("a:id", ns).text.split("/abs/")[-1]
    title = re.sub(r"\s+", " ", e.find("a:title", ns).text)
    pub = e.find("a:published", ns).text[:10]
    summ = re.sub(r"\s+", " ", e.find("a:summary", ns).text)
    print(f"{idv} | {pub} | {title}\n    {summ[:int(sys.argv[3]) if len(sys.argv)>3 else 0]}")
