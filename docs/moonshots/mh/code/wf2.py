"""wF1' at closer vertices: X-{k} acyclic and in every oriented 3-cycle through k the edge opposite k is >= the others."""
import sys, os, json
from collections import Counter
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../forks/code'))
from fk import nverts, mat, acyclic_on
def wf2(q, n, k):
    A = mat(q, n)
    if not acyclic_on(A, [v for v in range(n) if v != k]): return False
    for i in range(n):
        for j in range(n):
            if A[i][k] > 0 and A[k][j] > 0 and A[j][i] > 0:
                if A[j][i] < max(A[i][k], A[k][j]): return False
    return True
if __name__ == "__main__":
 for fn in sys.argv[1:]:
    c = Counter()
    for l in open(fn):
        d = json.loads(l)
        if d.get('cap'): continue
        q = tuple(d['u']); n = nverts(q)
        oks = [wf2(q, n, k) for k in d['goodk']]
        c['X'] += 1; c['some'] += any(oks); c['all'] += all(oks)
    print(fn, dict(c))
