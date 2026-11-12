"""Local patterns at the closer vertex k (geo outputs, rank 4, unique closer neighbour)."""
import sys, os, json
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../forks/code'))
from fk import mutate, M, nverts, mat, acyclic_on
from collections import Counter
from desc import global_descents

def info(q, n, k):
    A = mat(q, n)
    small = [(i, j) for i in range(n) for j in range(i + 1, n) if abs(A[i][j]) <= 1]
    inc = sum(1 for (i, j) in small if k in (i, j))
    rest_acyc = acyclic_on(A, [v for v in range(n) if v != k])
    gd = global_descents(q, n) or []
    # does every cyclic triangle contain k?
    return dict(nsmall=len(small), small_at_k=inc, rest_acyc=rest_acyc, k_is_gd=(k in gd), ngd=len(gd))

c = Counter()
for fn in sys.argv[1:]:
    for l in open(fn):
        d = json.loads(l)
        if d.get('cap') or d['ngood'] != 1: continue
        q = tuple(d['u']); n = nverts(q); k = d['goodk'][0]
        I = info(q, n, k)
        c[('rest_acyc', I['rest_acyc'])] += 1
        c[('k_is_gd', I['k_is_gd'], 'ngd', I['ngd'])] += 1
        c[('nsmall', I['nsmall'], 'at_k', I['small_at_k'])] += 1
for k, v in sorted(c.items(), key=str): print(k, v)
