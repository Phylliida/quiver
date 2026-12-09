import sys, time, pickle
sys.path.insert(0, '.')
from qlib import *
from exceptional import Q
out = {}
for name in sys.argv[1:]:
    t = time.time()
    par = mclass(Q[name])
    mem = list(par)
    best = None; cnts = []
    for M in mem:
        c = len(survivors(M)); cnts.append(c)
        if best is None or c < best[0]: best = (c, M)
    out[name] = (len(mem), best, Q[name], len(survivors(Q[name])))
    print(name, 'size', len(mem), 'rep-surv', len(survivors(Q[name])), 'min', best[0], 'median', sorted(cnts)[len(cnts)//2], '%.0fs' % (time.time()-t), flush=True)
pickle.dump(out, open('excsurv_%s.pkl' % '_'.join(sys.argv[1:]), 'wb'))
