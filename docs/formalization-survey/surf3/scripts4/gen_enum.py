"""Compute reps (orders 2..7), decomposition certificates and extension certificates."""
import sys, pickle, time
sys.path.insert(0, '.')
from certlib import *
from exceptional import Q as OFF
A2 = ((0, 1), (-1, 0)); K2 = ((0, 2), (-2, 0))
reps = {2: [A2, K2]}
# pass 1: discover classes (members as canonical sets)
classes = {2: [set(mclass(A2)), set(mclass(K2))]}
for k in range(2, 7):
    classes[k + 1] = []; found = []
    for R in reps[k]:
        for col in survivors(R):
            X = ext(R, col)
            C = canon(X)[0]
            if any(C in m for m in classes[k + 1]): continue
            par = mclass(X)
            if par is None: continue
            classes[k + 1].append(set(par)); found.append(X)
    # choose reps: min survivors member (by canonical member)
    reps[k + 1] = []
    for m in classes[k + 1]:
        best = min(m, key=lambda M: (len(survivors(M)), M))
        reps[k + 1].append(best)
    print(k + 1, len(reps[k + 1]), [len(survivors(R)) for R in reps[k + 1]], flush=True)
# tags
tags = {}
for k in reps:
    tags[k] = []
    for R in reps[k]:
        fs = find_fibsys(R)
        if fs is not None:
            tags[k].append(('dec', fs))
        else:
            name = [nm for nm, M in OFF.items() if len(M) == k and canon(M)[0] in mclass(R)]
            assert len(name) == 1, (k, R)
            tags[k].append(('exc', name[0]))
    print(k, [t[0] if t[0] == 'dec' else t[1] for t in tags[k]], flush=True)
# pass 2: certificates
certs = {}
for k in range(2, 7):
    targets = [Target(R) for R in reps[k + 1]]
    certs[k] = []
    for R in reps[k]:
        L = []
        for col in survivors(R):
            L.append((col, cert_for(ext(R, col), targets)))
        certs[k].append(L)
    print('certs', k, [len(L) for L in certs[k]], flush=True)
pickle.dump({'reps': reps, 'tags': tags, 'certs': certs}, open('enum_data.pkl', 'wb'))
