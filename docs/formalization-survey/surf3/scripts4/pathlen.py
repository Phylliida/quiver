import sys, time, collections
sys.path.insert(0, '.')
from qlib import *
from exceptional import Q
for name in sys.argv[1:]:
    t = time.time(); R = Q[name]; dist = collections.Counter(); fin = 0
    for col in survivors(R):
        X = ext(R, col)
        p = inf_path(X, limit=20000)
        if p is None: fin += 1
        else: dist[len(p)] += 1
    print(name, 'fin', fin, sorted(dist.items()), '%.0fs' % (time.time()-t), flush=True)
