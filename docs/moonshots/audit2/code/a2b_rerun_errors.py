"""Re-run the a2 instances that failed numerically (spectral_O returned None at 60 digits) at higher precision."""
import sys, json, os
os.environ['A2DPS'] = sys.argv[2] if len(sys.argv) > 2 else '300'
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/audit2/code')
import a2_thm12 as A
from alib2 import from_upper
agg = {}
for f in sys.argv[1].split(','):
    for l in open(f):
        if not l.startswith('{'): continue
        r = json.loads(l)
        if 'error' not in r: continue
        B0 = from_upper(r['B0']); out = A.analyse(B0, r['s'], 400)
        print(json.dumps(out, default=str), flush=True)
        for k, v in out.items():
            if k in ('n', 'B0', 's', 'B', 'classes', 'nG', 'Vtr', 'groups'): continue
            kk = '%s=%s' % (k, v); agg[kk] = agg.get(kk, 0) + 1
print('AGG', json.dumps(agg, sort_keys=True))
