import sys
# Usage: python3 -I assemble.py <template> <out.lean> ; fills the table placeholders from the downloaded .tm files.
k211 = "../docs/papers/k211-patel/K211-review-by-email/K211.tm"
k215 = "../docs/papers/k215/candidate-k215_k215.tm"
def lines(path):
    t = open(path, encoding="ascii").read()
    assert t.endswith("\n") and '"' not in t and "\\" not in t
    return t[:-1].split("\n")
def file_lit(path, name):
    ls = lines(path)
    out = [f"def {name} : List String :="]
    for i, l in enumerate(ls):
        pre = "  [" if i == 0 else "   "
        post = "]" if i == len(ls) - 1 else ","
        out.append(f'{pre}"{l}"{post}')
    return "\n".join(out)
def std_lit(path, name):
    ls = lines(path)
    assert ls[0] == "#! start 0"
    rows = []
    for i, l in enumerate(ls[1:]):
        q, r, w, d, y = l.split()
        assert (int(q), int(r)) == (i // 2, i % 2) and d in "LR" and w in "01"
        rows.append(f"some ({w}, {'.right' if d == 'R' else '.left'}, {y})")
    Q = len(rows) // 2
    assert max(int(l.split()[4]) for l in ls[1:]) == Q
    rows += ["none", "none"]
    out = [f"def {name} : List StdEntry :="]
    for k in range(0, len(rows), 2):
        pre = "  [" if k == 0 else "   "
        post = "]" if k + 2 == len(rows) else ","
        out.append(f"{pre}{rows[k]}, {rows[k+1]}{post}  -- state {k // 2}")
    return "\n".join(out)
tpl = open(sys.argv[1], encoding="utf-8").read()
tpl = tpl.replace("@@K211FILE@@", file_lit(k211, "k211File")).replace("@@K215FILE@@", file_lit(k215, "k215File"))
tpl = tpl.replace("@@K211STD@@", std_lit(k211, "k211Std")).replace("@@K215STD@@", std_lit(k215, "k215Std"))
open(sys.argv[2], "w", encoding="utf-8").write(tpl)
