import sys
# Usage: python3 -I gen.py <table.tm> <leanName> ; prints a Lean list literal of StdEntry.
path, name = sys.argv[1], sys.argv[2]
text = open(path, encoding="ascii").read()
lines = [l for l in text.split("\n") if l.strip()]
assert lines[0] == "#! start 0", lines[0]
rows = []
for i, l in enumerate(lines[1:]):
    q, r, w, d, y = l.split()
    q, r, w, y = int(q), int(r), int(w), int(y)
    assert (q, r) == (i // 2, i % 2), (i, l)
    assert d in ("L", "R") and w in (0, 1)
    rows.append((w, d, y))
halt = max(y for (_, _, y) in rows)
Q = len(rows) // 2
assert halt == Q, (halt, Q)
out = []
for i, (w, d, y) in enumerate(rows):
    dd = ".right" if d == "R" else ".left"
    out.append(f"some ({w}, {dd}, {y})")
out += ["none", "none"]
print(f"-- {path}: {Q} working states, halt label {halt}, {len(rows)} rows")
print(f"def {name} : List StdEntry :=")
body = []
for k in range(0, len(out), 2):
    sep = "," if k + 2 < len(out) else "]"
    body.append(f"   {out[k]}, {out[k+1]}{sep}  -- state {k//2}")
body[0] = "  [" + body[0][3:]
print("\n".join(body))
