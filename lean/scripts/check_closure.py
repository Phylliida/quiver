# Usage: python3 scripts/check_closure.py [--strict] [--list] QuiverMutation.Some.Module ...
# Lists the transitive QuiverMutation import closure size and any forbidden modules.
# Default rule (readable decidability, 2026-11-29): forbidden are
#   * every module under QuiverMutation.Wide (the file Wide.lean and the directory Wide/),
#   * every module in the directory QuiverMutation.UserImpl.Cap. (note the dot: CapGeneric, CapGenericB, CapSage
#     are allowed; they are about genericity of sageS, not the CAP entry bound),
#   * every QuiverMutation.UserImpl.Term* module.
# --strict: the older rule, which also forbids every QuiverMutation.UserImpl.Cap* module (prefix without the dot).
# --list: also print the whole closure, one module per line.
import sys, os, re
root = "/home/bepis/math/quiver-mutation/lean"
args = [a for a in sys.argv[1:] if not a.startswith("--")]
strict = "--strict" in sys.argv
listing = "--list" in sys.argv
def path(mod): return os.path.join(root, *mod.split(".")) + ".lean"
def imports(mod):
    p = path(mod)
    if not os.path.exists(p): return []
    out = []
    for line in open(p):
        m = re.match(r"\s*import\s+(\S+)", line)
        if m: out.append(m.group(1))
    return [x for x in out if x.startswith("QuiverMutation")]
def forbidden(x):
    if x == "QuiverMutation.Wide" or x.startswith("QuiverMutation.Wide."): return True
    if x.startswith("QuiverMutation.UserImpl.Term"): return True
    if strict: return x.startswith("QuiverMutation.UserImpl.Cap")
    return x.startswith("QuiverMutation.UserImpl.Cap.")
seen = set(); stack = list(args)
while stack:
    m = stack.pop()
    if m in seen: continue
    seen.add(m); stack.extend(imports(m))
bad = sorted(x for x in seen if forbidden(x))
if listing:
    for x in sorted(seen): print(x)
print(len(seen), "modules in closure;", "strict rule;" if strict else "rule: no Wide*, no UserImpl.Cap.*, no UserImpl.Term*;", "forbidden:", bad)
