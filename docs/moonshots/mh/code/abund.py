"""Rank-4 abundant quivers (|b| in [2,R]) that pass the local filters (every cyclic triangle has C>4; every vertex has
acyclic In and Out (Warkentin Rem 2.2) -> vortex-free), are not acyclic and not forks.  Prints them (up to S4 x reversal)."""
import sys, os, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../forks/code'))
from fk import mat, is_acyclic, is_fork, canon, acyclic_on

def local_ok(q, n):
    A = mat(q, n)
    for i, j, k in itertools.combinations(range(n), 3):
        # cyclic?
        a, b, c = A[i][j], A[j][k], A[k][i]
        if (a > 0 and b > 0 and c > 0) or (a < 0 and b < 0 and c < 0):
            a, b, c = abs(a), abs(b), abs(c)
            if a * a + b * b + c * c - a * b * c <= 4:
                return False
    for v in range(n):
        ins = [i for i in range(n) if A[i][v] > 0]
        outs = [i for i in range(n) if A[v][i] > 0]
        if not acyclic_on(A, ins) or not acyclic_on(A, outs):
            return False
    return True

n = int(sys.argv[1]); R = int(sys.argv[2])
m = n * (n - 1) // 2
vals = [v for v in range(-R, R + 1) if abs(v) >= 2]
found = set()
cnt = 0
for q in itertools.product(vals, repeat=m):
    if is_acyclic(q, n) or not local_ok(q, n) or is_fork(q, n):
        continue
    c = canon(q, n, opp=True)
    if c not in found:
        found.add(c)
        print(c, flush=True)
print('total classes', len(found))
