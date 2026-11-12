"""a2 checks on tree-shaped acyclic B0 (ties in u, i.e. several transjective summands with equal u, occur here).
Usage: python a2c_trees.py n trials maxlen seed"""
import sys, random, json, time
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/audit2/code')
import a2_thm12 as A
from alib2 import *
n, trials, maxlen, seed = map(int, sys.argv[1:5]); rnd = random.Random(seed); agg = {}
for tr in range(trials):
    B0 = [[0] * n for _ in range(n)]
    for v in range(1, n):
        p = rnd.randrange(v); w = rnd.choice([1, 1, 1, 2, 3]); B0[p][v] = w; B0[v][p] = -w
    s = [rnd.randrange(n) for _ in range(rnd.randint(2, maxlen))]
    try: r = A.analyse(B0, s, 400)
    except Exception as e: r = dict(error=repr(e)[:200], B0=upper(B0), s=s)
    if 'Vtr' in r: r['ties'] = r['Vtr'] - r['groups']
    print(json.dumps(r, default=str), flush=True)
    for k, v in r.items():
        if k in ('n', 'B0', 's', 'B', 'classes', 'nG', 'Vtr', 'groups'): continue
        kk = '%s=%s' % (k, v) if k != 'ties' else ('ties>0=%s' % (v > 0)); agg[kk] = agg.get(kk, 0) + 1
print('AGG', json.dumps(agg, sort_keys=True))
