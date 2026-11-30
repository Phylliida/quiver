# Usage: python3 scripts/check_closure.py QuiverMutation.Some.Module ...
# Lists the transitive QuiverMutation import closure size and any forbidden modules (Wide/, UserImpl/Cap*, UserImpl/Term*).
import sys, os, re
root = "/home/bepis/math/quiver-mutation/lean"
def path(mod): return os.path.join(root, *mod.split(".")) + ".lean"
def imports(mod):
    p = path(mod)
    if not os.path.exists(p): return []
    out = []
    for line in open(p):
        m = re.match(r"\s*import\s+(\S+)", line)
        if m: out.append(m.group(1))
        elif line.strip() and not line.startswith("import") and not line.startswith("--") and not line.startswith("/-"):
            if not line.strip().startswith("import"): pass
    return [x for x in out if x.startswith("QuiverMutation")]
seen = set(); stack = list(sys.argv[1:])
while stack:
    m = stack.pop()
    if m in seen: continue
    seen.add(m); stack.extend(imports(m))
bad = sorted(x for x in seen if x.startswith("QuiverMutation.Wide") or x.startswith("QuiverMutation.UserImpl.Cap") or x.startswith("QuiverMutation.UserImpl.Term"))
print(len(seen), "modules in closure; forbidden:", bad)
