"""Robustness of the strategy in s: rerun mode 'a', rel=+1 with s^2 = base^(1/root) for several (base, root) and
record outcomes. usage: svariants.py IN.jsonl OUT.jsonl [maxX]"""
import sys, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import accel_descent as AD
from accel_descent import SL, M
SV = [(2, None), (3, None), (5, 'n+2'), (2, '2n+3'), (7, None), (3, '2n+1')]
inp, outp = sys.argv[1], sys.argv[2]; maxX = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 9
fo = open(outp, 'w')
for l in open(inp):
    d = json.loads(l)
    if d['X'] > maxX: continue
    sel = SL.select(d['B'])
    if sel.get('type') != 'wild' or sel.get('status') == 'nolambda' or sel['+']['status'] != 'pass': continue
    od = sel['+']['od']; n = len(d['B']); res = {}
    for base, root in SV:
        r = {None: n + 1, 'n+2': n + 2, '2n+3': 2 * n + 3, '2n+1': 2 * n + 1}[root]
        try:
            out, e = AD.descend(od, 'a', 1, s2base=base, s2root=r, cap_time=60)
            res['%d^(1/%d)' % (base, r)] = (out, e.macros, e.plain)
        except Exception as ex: res['%d^(1/%d)' % (base, r)] = ('ERROR', repr(ex)[:100])
    fo.write(json.dumps(dict(id=d['id'], family=d['family'], X=d['X'], truth=d.get('truth'), res=res)) + '\n'); fo.flush()
