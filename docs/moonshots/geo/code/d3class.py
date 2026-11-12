"""Classify moves i in {j,k} at Z = mu_l mu_j mu_k A (A acyclic, d(Z)=3) by local features.
Features: i=j: |Z_jl| (capped 3).  i=k (k!=l): (|A_jk|, |Z_kl|) capped 3, and whether j is a sink/source of A,
whether l is adjacent to ... .  Output: feature -> [#keep, #nokeep, nokeep exact-distance histogram].
Also counts i notin {j,k,l} failures (fresh vertex) and w=kjk failures.
usage: d3class.py n R p0 T seed"""
import sys, random
from collections import Counter, defaultdict
sys.path.insert(0, __import__('os').path.dirname(__file__))
from load import mutate, Mx, acyclic_on

n, R, p0, T, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
random.seed(seed)
V = list(range(n))


def acyc(B):
    return acyclic_on(B, V)


def dle(B, r, last=-1):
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


def ss(B, v):
    return all(B[v][x] >= 0 for x in V) or all(B[v][x] <= 0 for x in V)


c = lambda x: min(abs(x), 3)
tab = defaultdict(lambda: [0, 0, Counter()])
ex = {}
other = Counter()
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
                other['Z d=3'] += 1
                m = Mx(Z)
                for i in V:
                    if i == l:
                        continue
                    Y = mutate(Z, i)
                    kp = keeps(Z, Y, m)
                    if i == j:
                        f = ('i=j', 'w=kjk' if l == k else 'l new', '|Zjl|=%d' % c(Z[j][l]))
                    elif i == k:
                        f = ('i=k', '|Ajk|=%d' % c(A[j][k]), '|Zkl|=%d' % c(Z[k][l]),
                             'j ss' if ss(A, j) else 'j not ss')
                    else:
                        f = ('fresh',)
                    e = tab[f]
                    if kp:
                        e[0] += 1
                    else:
                        e[1] += 1
                        dd = next((r for r in range(5) if dle(Y, r)), 5)
                        e[2][dd] += 1
                        if (f, dd) not in ex:
                            ex[(f, dd)] = (A, (k, j, l), i)
print(sys.argv[1:], dict(other))
for f in sorted(tab, key=str):
    print(f, tab[f][0], tab[f][1], dict(tab[f][2]))
for key in sorted(ex, key=str):
    print('EX', key, ex[key])
