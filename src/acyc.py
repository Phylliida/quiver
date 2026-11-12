"""Reflection classes of connected acyclic rank-4 quivers with weights <= W (arrows i->j for i<j, weight a_ij)."""
import sys, itertools
sys.path.insert(0, 'src')
from qm import *
n = 4
def connected(q):
    M = mat(q, n); seen = {0}; st = [0]
    while st:
        i = st.pop()
        for j in range(n):
            if M[i][j] and j not in seen: seen.add(j); st.append(j)
    return len(seen) == n
cache = {}
def refl_class(q):
    """min canonical form over the sink/source reflection class of an acyclic quiver q (labelled tuple)."""
    c0 = canon(q, n)
    if c0 in cache: return cache[c0]
    seen = {c0}; st = [c0]
    while st:
        x = st.pop(); M = mat(x, n)
        for k in range(n):
            ins = any(M[a][k] > 0 for a in range(n)); outs = any(M[k][b] > 0 for b in range(n))
            if ins and outs: continue
            y = canon(mutate(x, k, n), n)
            if y not in seen: seen.add(y); st.append(y)
    r = min(seen)
    for x in seen: cache[x] = r
    return r
def acyclic_classes(W):
    classes = {}
    for a in itertools.product(range(W + 1), repeat=6):
        if not connected(a): continue
        classes.setdefault(refl_class(a), a)
    return classes
