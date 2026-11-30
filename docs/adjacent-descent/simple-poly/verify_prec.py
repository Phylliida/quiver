"""Precision sanity check: rerun mode 'a' (rel=+1) with a 3000-digit floor and compare outcome and final basis W with
the default (certified, auto-doubling) run. usage: verify_prec.py IN.jsonl [minX] [maxcount]"""
import sys, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import accel_descent as AD
from accel_descent import SL, Beacon, Engine
inp = sys.argv[1]; minX = int(sys.argv[2]) if len(sys.argv) > 2 else 0; maxc = int(sys.argv[3]) if len(sys.argv) > 3 else 40
tot = bad = 0
for l in open(inp):
    d = json.loads(l)
    if d['X'] < minX: continue
    sel = SL.select(d['B'])
    if sel.get('type') != 'wild' or sel.get('status') == 'nolambda' or sel['+']['status'] != 'pass': continue
    od = sel['+']['od']; res = []
    for floor in (0, 3000):
        e = Engine(od.U, Beacon(od, 1), 'a', cap_time=120, dps0=floor); out = e.run(); res.append((out, e.W, e.plain))
    tot += 1
    if res[0] != res[1]: bad += 1; print('DIFF', d['id'], res[0][0], res[1][0], res[0][2], res[1][2], flush=True)
    if tot >= maxc: break
print('precision check %s (X>=%d): %d compared, %d differences' % (inp, minX, tot, bad))
