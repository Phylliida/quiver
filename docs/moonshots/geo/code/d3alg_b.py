"""Random algebraic test of G at d=4 / G'' at d=3.
A acyclic (topological order 0..n-1), reduced word w=(k,j,l), Z = mu_l mu_j mu_k A, keep only d(Z)=3 exactly.
For each i != l: keep = some maximal entry of Z keeps |.|>=M in mu_i Z; low = M(mu_i Z) < M(Z).
If not keep: compute d(mu_i Z) (<=3 or 4).  A counterexample to G'' (resp. G) at an away move would be
not keep (resp. low) with d(mu_i Z) = 4.
usage: d3alg.py n R p0 T seed"""
import sys, random
from collections import Counter
sys.path.insert(0, __import__('os').path.dirname(__file__))
from load import mutate, Mx, acyclic_on

n, R, p0, T, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
random.seed(seed)
V = list(range(n))


def acyc(B):
    return acyclic_on(B, V)


def dle(B, r, last=-1):
    """is d(B) <= r ?"""
    if acyc(B):
        return True
    if r == 0:
        return False
    for x in V:
        if x != last and dle(mutate(B, x), r - 1, x):
            return True
    return False


def keeps(Z, Y, m):
    return any(abs(Z[p][q]) == m and abs(Y[p][q]) >= m for p in V for q in V if p < q)


cnt = Counter(); ex = {}


def note(key, val):
    cnt[key] += 1
    if key not in ex:
        ex[key] = val


for t in range(T):
    A = [[0] * n for _ in V]
    for a in V:
        for b in range(a + 1, n):
            w = 0 if random.random() < p0 else random.randint(1, R)
            A[a][b] = w; A[b][a] = -w
    for k in V:
        W1 = mutate(A, k)
        for j in V:
            if j == k:
                continue
            W2 = mutate(W1, j)
            for l in V:
                if l == j:
                    continue
                Z = mutate(W2, l)
                if dle(Z, 2):
                    continue
                cnt['Z d=3'] += 1
                m = Mx(Z)
                for i in V:
                    if i == l:
                        continue
                    Y = mutate(Z, i)
                    kp = keeps(Z, Y, m); low = Mx(Y) < m
                    if kp:
                        continue
                    role = ("i=j |Zjl|=%d" % min(abs(Z[j][l]),3)) if i == j else (("i=k |Zkl|=%d |Ajk|=%d |Y2kl|=%d" % (min(abs(Z[k][l]),3), min(abs(A[j][k]),3), min(abs(W2[k][l]),3))) if i == k else "i other")
                    if l == k:
                        role += ',w=kjk'
                    dd = next((r for r in range(5) if dle(Y, r)), 5)
                    key = (role, 'low' if low else 'nokeep', 'd(muiZ)=%d' % dd)
                    note(key, (A, (k, j, l), i))
print('n', n, 'R', R, 'p0', p0, 'T', T, 'seed', seed)
for key in sorted(cnt, key=str):
    print(key, cnt[key], ex.get(key, ''))
