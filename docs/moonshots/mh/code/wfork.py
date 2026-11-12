"""Weak-fork test at closer vertices.
weak fork with por k:  (A) X - {k} acyclic;  (B) for all i -> k -> j:  j -> i and |b_ji| >= max(|b_ik|, |b_kj|).
For every geo record (non-fork, d>=1) and every closer vertex k, test A, B; report failures."""
import sys, os, json
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../forks/code'))
from fk import mutate, M, nverts, mat, acyclic_on
from collections import Counter

def wf(q, n, k, strict=False):
    A = mat(q, n)
    a = acyclic_on(A, [v for v in range(n) if v != k])
    b = True
    for i in range(n):
        for j in range(n):
            if A[i][k] > 0 and A[k][j] > 0:
                c = A[j][i]
                if c <= 0 or c < max(A[i][k], A[k][j]) or (strict and c == max(A[i][k], A[k][j])):
                    b = False
    return a, b

if __name__ == '__main__':
    for fn in sys.argv[1:]:
        c = Counter(); ex = []
        for l in open(fn):
            d = json.loads(l)
            if d.get('cap'): continue
            q = tuple(d['u']); n = nverts(q)
            anyok = False
            for k in d['goodk']:
                a, b = wf(q, n, k)
                c[(a, b)] += 1
                anyok |= (a and b)
                if not (a and b) and len(ex) < 4:
                    ex.append((q, d['D'], k, a, b))
            c['X_some_closer_wf'] += anyok
            c['X'] += 1
        print(fn, dict(c))
        for e in ex: print('   fail', e)
