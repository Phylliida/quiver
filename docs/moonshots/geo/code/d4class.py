"""Depth-L classification (default L=4). A acyclic, w random/all reduced words of length L, Z = mu_w A, keep d(Z)=L.
For i != w_L with NO maximal entry kept by mu_i: record
  t = last position of i in w (or 'fresh'), and the profile (|b_{i,w_s}| measured just before mutating w_s, s>t),
  capped at 2; plus exact d(mu_i Z).
Hypothesis H(L): non-keep => i occurs in w and the profile has entries <=1 with at most one 1; all such have
d(mu_i Z) <= L.  usage: d4class.py n R p0 T seed L [mode all|rand K]"""
import sys, random, itertools
from collections import Counter, defaultdict
sys.path.insert(0, __import__('os').path.dirname(__file__))
from load import mutate, Mx, acyclic_on

n, R, p0, T, seed, L = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
mode = sys.argv[7] if len(sys.argv) > 7 else 'all'
K = int(sys.argv[8]) if len(sys.argv) > 8 else 50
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


def words():
    if mode == 'all':
        def rec(w):
            if len(w) == L:
                yield tuple(w); return
            for x in V:
                if not w or x != w[-1]:
                    yield from rec(w + [x])
        yield from rec([])
    else:
        for _ in range(K):
            w = []
            for _ in range(L):
                w.append(random.choice([x for x in V if not w or x != w[-1]]))
            yield tuple(w)


tab = defaultdict(lambda: [0, 0, Counter()])
ex = {}
cnt = Counter()
for t_ in range(T):
    A = [[0] * n for _ in V]
    for a in V:
        for b in range(a + 1, n):
            w_ = 0 if random.random() < p0 else random.randint(1, R)
            A[a][b] = w_; A[b][a] = -w_
    for w in words():
        Qs = [A]
        for x in w:
            Qs.append(mutate(Qs[-1], x))
        Z = Qs[-1]
        if dle(Z, L - 1):
            continue
        cnt['Z d=L'] += 1
        m = Mx(Z)
        for i in V:
            if i == w[-1]:
                continue
            Y = mutate(Z, i)
            if i in w:
                t = max(s for s in range(L) if w[s] == i)
                prof = tuple(min(abs(Qs[s][i][w[s]]), 2) for s in range(t + 1, L))
                f = ('pos %d' % (t + 1), prof)
            else:
                f = ('fresh',)
            kp = keeps(Z, Y, m)
            e = tab[f]
            if kp:
                e[0] += 1
            else:
                e[1] += 1
                dd = next((r for r in range(L + 2) if dle(Y, r)), L + 2)
                e[2][dd] += 1
                if (f, dd) not in ex:
                    ex[(f, dd)] = (A, w, i)
print(sys.argv[1:], dict(cnt))
for f in sorted(tab, key=str):
    print(f, tab[f][0], tab[f][1], dict(tab[f][2]))
for k in sorted(ex, key=str):
    print('EX', k, ex[k])
