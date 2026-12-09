"""Enumerate connected mutation-finite classes of orders 3..K by the FeST inductive procedure."""
import sys, itertools, pickle, time
sys.path.insert(0, '.')
from qlib import *
K = int(sys.argv[1]) if len(sys.argv) > 1 else 6
classes = {}   # order -> list of (rep, set of canon members)
def find_class(X, order):
    C = canon(X)[0]
    for idx, (rep, mem) in enumerate(classes.setdefault(order, [])):
        if C in mem: return idx
    return None
# order 3
for w in itertools.product(range(-2, 3), repeat=3):
    if sum(1 for x in w if x) < 2 or w not in A3: continue
    M = ((0, w[0], -w[2]), (-w[0], 0, w[1]), (w[2], -w[1], 0))
    if find_class(M, 3) is None:
        par = mclass(M); classes[3].append((M, set(par)))
print(3, [len(m) for _, m in classes[3]], flush=True)
stats = {}
for k in range(3, K):
    t = time.time(); ninf = 0; nfin = 0; ncand = 0
    for (R, _) in list(classes[k]):
        for col in survivors(R):
            X = ext(R, col); ncand += 1
            if find_class(X, k + 1) is not None: nfin += 1; continue
            par = mclass(X, limit=300000)
            if par is None: ninf += 1; continue
            nfin += 1
            classes[k + 1].append((X, set(par)))
    print(k + 1, 'cands', ncand, 'inf', ninf, 'fin', nfin, 'classes', [len(m) for _, m in classes[k + 1]], '%.0fs' % (time.time() - t), flush=True)
pickle.dump({k: [(R, sorted(m)) for R, m in v] for k, v in classes.items()}, open('classes%d.pkl' % K, 'wb'))
