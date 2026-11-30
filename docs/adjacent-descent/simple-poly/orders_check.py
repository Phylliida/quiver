"""All-orders check (rank <= 5): exact lam+ test at every linear order, descent (mode a, rel=+1) at every passing order.
A NO quiver reaching an acyclic form at a passing order, or a YES quiver with no passing order reaching one, would be
a criterion failure. Also checks that select's O+ orientation is among the passing orientations.
usage: orders_check.py IN.jsonl OUT.jsonl [maxn]"""
import sys, json, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import accel_descent as AD
from accel_descent import SL, M
inp, outp = sys.argv[1], sys.argv[2]; maxn = int(sys.argv[3]) if len(sys.argv) > 3 else 5
fo = open(outp, 'w')
for l in open(inp):
    d = json.loads(l); B = d['B']; n = len(B)
    if n > maxn: continue
    sel = SL.select(B); Oplus = sel.get('+', {}).get('O') if isinstance(sel.get('+'), dict) else None
    passing = []; res = {}
    for perm in itertools.permutations(range(n)):
        O = SL.orient(B, perm)
        if any(O == p[0] for p in passing): continue          # one order per orientation
        od = M.ExactOrder(B, perm, dominance=False)
        if od.type != 'wild' or not SL.lam_pass(od, '+'): continue
        out, e = AD.descend(od, 'a', 1, cap_time=30)
        passing.append((O, perm, out, e.macros))
    rec = dict(id=d['id'], family=d['family'], truth=d.get('truth'), n=n, X=d['X'], lam=sel.get('+', {}).get('status') if isinstance(sel.get('+'), dict) else sel.get('status', sel.get('type')),
               n_pass=len(passing), outs=[(list(p[1]), p[2], p[3]) for p in passing],
               Oplus_in_passing=(Oplus is not None and any(p[0] == Oplus for p in passing)),
               Oplus_unique=(len(passing) == 1 and Oplus is not None and passing[0][0] == Oplus))
    fo.write(json.dumps(rec) + '\n'); fo.flush()
