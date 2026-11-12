"""Rank-4 acyclic census: reflection classes of acyclic quivers with weights <= W; for each, flood the signed braid orbit of the
Euler matrix up to cap and list the reflection classes of all acyclic-type matrices met.  usage: e15_census.py W cap [nodelimit]"""
import sys, subprocess, itertools, collections
sys.path.insert(0, 'src')
from qm import *
from acyc import *
W, cap = int(sys.argv[1]), int(sys.argv[2]); limit = sys.argv[3] if len(sys.argv) > 3 else "3000000"
classes = acyclic_classes(W)
print("W", W, "reflection classes of connected acyclic rank-4 quivers:", len(classes), flush=True)
multi = 0; hist = collections.Counter(); trunc = 0; maxnodes = 0
for rep, a in sorted(classes.items()):
    u = [-x for x in a]
    out = subprocess.run(["./braidflood", str(cap), limit] + [str(x) for x in u], input="", capture_output=True, text=True, env={"DUMP_ACYC": "1"}).stdout
    found = set(); nodes = None
    for line in out.splitlines():
        if line.startswith("A "):
            found.add(refl_class(tuple(int(x) for x in line.split()[1:])))
        elif line.startswith("done"): nodes = int(line.split()[4])
        elif line.startswith("node limit"): trunc += 1
    assert rep in found; maxnodes = max(maxnodes, nodes or 0)
    hist[len(found)] += 1
    if len(found) > 1:
        multi += 1
        print("  class", a, "orbit nodes", nodes, "acyclic classes in orbit:", sorted(found)[:6], flush=True)
print("classes whose capped braid orbit meets >1 reflection class:", multi, " histogram:", dict(hist), " truncated:", trunc, " max orbit nodes:", maxnodes)
