"""Print explicit states for stall macro-steps (data/stalls.json): heights (log10, positional), G, the move, and the
next few macro-steps with the change of P3 = sum log10 h. usage: stall_examples.py [count] [maxn] [class]"""
import sys, json, os, glob
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import accel_descent as AD
from accel_descent import SL, M, mpmath
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data')
cnt = int(sys.argv[1]) if len(sys.argv) > 1 else 6; maxn = int(sys.argv[2]) if len(sys.argv) > 2 else 4
inst = {}
for f in glob.glob(os.path.join(D, 'fam*.jsonl')):
    for l in open(f): d = json.loads(l); inst[d['id']] = d
cl = sys.argv[3] if len(sys.argv) > 3 else None
stalls = [s for s in json.load(open(os.path.join(D, 'stalls.json'))) if s[0] <= maxn and s[3] == 'a' and (cl is None or s[5] == cl)]
seen = set(); shown = 0
for n, iid, at, mode, idx, c, mv in sorted(stalls, key=lambda s: (s[0], s[4])):
    if (iid, at) in seen or iid not in inst: continue
    seen.add((iid, at)); B = inst[iid]['B']
    od = SL.select(B)['+']['od'] if at == 'O+' else M.ExactOrder(B, tuple(range(len(B))))
    e = AD.Engine(od.U, AD.Beacon(od, 1), 'a', potlog=True)
    print('=' * 100); print('%s at %s, n=%d, order %s, U=%s' % (iid, at, n, od.order, od.U))
    for k in range(1, idx + 4):
        if AD.acyclic_D(e.G) is not None: print('  acyclic reached'); break
        hb = [float(mpmath.log10(x)) for x in e.h]; Gb = [r[:] for r in e.G]
        r = e.macro()
        if r is None: print('  STUCK'); break
        ha = [float(mpmath.log10(x)) for x in e.h]
        tag = '<<< STALL' if k == idx else ''
        if k >= idx - 1:
            print('  macro %d %s %s' % (k, r[0], tag))
            print('     heights before (log10): %s' % ['%.4f' % x for x in hb])
            print('     G before: %s' % Gb)
            print('     heights after  (log10): %s   dP3 = %+.6f' % (['%.4f' % x for x in ha], sum(ha) - sum(hb)))
    shown += 1
    if shown >= cnt: break
