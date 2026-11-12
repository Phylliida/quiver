"""E11: total properness + Alexander invariance on rank-4 classes of seeds with M==R. args: R cap"""
import sys, itertools
from collections import defaultdict, Counter
sys.path.insert(0, 'src')
from qm import *
from pot import *
from coq import *
n = 4
R = int(sys.argv[1]); cap = int(sys.argv[2])
def connected(q):
    M = mat(q, n); seen = {0}; st = [0]
    while st:
        v = st.pop()
        for w in range(n):
            if M[v][w] != 0 and w not in seen: seen.add(w); st.append(w)
    return len(seen) == n
done = {}; classes = []
nonproper_classes = 0; alex_var = 0
for q in itertools.product(range(-R, R + 1), repeat=6):
    if q[0] > 0 or mpot(q) != R or canon(q, n) != q or not connected(q) or q in done: continue
    best = minimax_pot(q, n, mpot, cap, unlabeled=True, limit=200000)
    low = [x for x in best if mpot(x) <= R]
    for x in low: done[x] = len(classes)
    invs = set(); nonproper = 0; multi = 0
    for x in best:
        po = proper_orders(x, n)
        if not po: nonproper += 1; continue
        a = set(alex(unip(x, n, p)) for p in po)
        if len(a) > 1: multi += 1
        invs |= a
    acyc = any(is_acyclic(x, n) for x in best)
    classes.append(dict(rep=min(low, key=lambda x: (mpot(x), x)), size=len(best), nonproper=nonproper, invs=invs, acyc=acyc, multi=multi))
print('R', R, 'cap', cap, 'classes', len(classes))
print(' classes with some non-proper quiver:', sum(1 for c in classes if c['nonproper']),
      ' all non-proper:', sum(1 for c in classes if c['nonproper'] == c['size']))
print(' classes (fully proper within cap) with >1 Alexander value:', sum(1 for c in classes if not c['nonproper'] and len(c['invs']) > 1))
print(' quivers with several proper orders giving different alex:', sum(c['multi'] for c in classes))
print(' mutation-acyclic (acyclic quiver found within cap):', sum(1 for c in classes if c['acyc']),
      ' of which with non-proper quivers:', sum(1 for c in classes if c['acyc'] and c['nonproper']))
tp = [c for c in classes if not c['nonproper'] and len(c['invs']) == 1]
coll = defaultdict(list)
for c in tp: coll[next(iter(c['invs']))].append(c)
sizes = Counter(len(v) for v in coll.values())
print(' totally-proper classes:', len(tp), ' distinct Alexander polys:', len(coll), ' collision sizes:', sorted(sizes.items()))
import pickle
pickle.dump(classes, open(f'out_e11_R{R}.pkl', 'wb'))
