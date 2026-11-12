"""Test local choice rules against the exact set of closer neighbours (from geo.py output files).
For each X: G = set of vertices k with d(mu_k X) = d(X)-1.  A rule picks a set of vertices (ties); report how often
every / some tied choice lies in G."""
import sys, os, json
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../forks/code'))
from fk import mutate, M, W, nverts, mat
from collections import Counter

def cyc_triangles(q, n):
    A = mat(q, n); out = []
    for i in range(n):
        for j in range(n):
            for k in range(n):
                if i < j and i < k and j != k and A[i][j] > 0 and A[j][k] > 0 and A[k][i] > 0:
                    out.append((i, j, k))
    return out, A

def rules(q, n):
    nb = [mutate(q, k, n) for k in range(n)]
    R = {}
    def argmin(f):
        vals = [f(k) for k in range(n)]
        m = min(vals)
        return {k for k in range(n) if vals[k] == m}
    R['minM'] = argmin(lambda k: M(nb[k]))
    R['minMW'] = argmin(lambda k: (M(nb[k]), W(nb[k])))
    R['minW'] = argmin(lambda k: W(nb[k]))
    R['minsorted'] = argmin(lambda k: sorted((abs(x) for x in nb[k]), reverse=True))
    R['minsq'] = argmin(lambda k: sum(x * x for x in nb[k]))
    # descent of the max-weight edge: vertices k opposite a maximal edge in a cyclic triangle with ab<2c
    tris, A = cyc_triangles(q, n)
    return R

files = sys.argv[1:]
for fn in files:
    stat = {}
    tot = 0
    for l in open(fn):
        d = json.loads(l)
        if d.get('cap'):
            continue
        q = tuple(d['u']); n = nverts(q)
        G = set(d['goodk'])
        tot += 1
        for name, S in rules(q, n).items():
            s = stat.setdefault(name, Counter())
            s['all'] += S <= G
            s['some'] += bool(S & G)
    print(fn, tot, {k: (v['all'], v['some']) for k, v in stat.items()})
