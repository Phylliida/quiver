"""Fresh-vertex test: A acyclic, w a random reduced word of length L, Z = mu_w A, i notin supp(w):
does mu_i keep a maximal entry of Z?  Also: is Z - supp(w) acyclic?  And do oriented 3-cycles through i
always contain a vertex of supp(w)?  usage: fresh.py n R p0 L T seed"""
import sys, random, itertools
from collections import Counter
sys.path.insert(0, __import__('os').path.dirname(__file__))
from load import mutate, Mx, acyclic_on

n, R, p0, L, T, seed = map(float, sys.argv[1:7]); n, R, L, T, seed = int(n), int(R), int(L), int(T), int(seed)
random.seed(seed)
V = list(range(n))
cnt = Counter(); ex = {}


def note(k, v):
    cnt[k] += 1
    if k not in ex:
        ex[k] = v


def keeps(Z, Y, m):
    return any(abs(Z[p][q]) == m and abs(Y[p][q]) >= m for p in V for q in V if p < q)


for t in range(T):
    A = [[0] * n for _ in V]
    for a in V:
        for b in range(a + 1, n):
            w = 0 if random.random() < p0 else random.randint(1, R)
            A[a][b] = w; A[b][a] = -w
    # random reduced word with support size <= n-1
    w = []
    s = random.randint(1, n - 1)
    supp_allowed = random.sample(V, s)
    for _ in range(L):
        c = [x for x in supp_allowed if not w or x != w[-1]]
        if not c:
            break
        w.append(random.choice(c))
    Z = A
    for x in w:
        Z = mutate(Z, x)
    S = set(w)
    m = Mx(Z)
    cnt['tests'] += 1
    if not acyclic_on(Z, [v for v in V if v not in S]):
        note('Z-supp cyclic', (A, w))
    for i in V:
        if i in S:
            continue
        Y = mutate(Z, i)
        cnt['moves'] += 1
        if not keeps(Z, Y, m):
            note('fresh i no keep (|w|=%d)' % len(w), (A, w, i))
        if Mx(Y) < m:
            note('fresh i lowers M', (A, w, i))
print(sys.argv[1:])
for k in sorted(cnt, key=str):
    print(k, cnt[k], ex.get(k, ''))
