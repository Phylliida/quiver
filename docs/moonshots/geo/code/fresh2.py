"""Strong fresh-vertex tests. A acyclic (topological order 0..n-1), w random reduced word, S=supp(w), Z=mu_w A.
T1: for u<v both notin S: Z_uv >= 0 (forward) and Z_uv <= #paths u->v in A.
T2: for i notin S and every oriented 3-cycle {p,q,i}: |Z_pq| <= max(|Z_pi|,|Z_qi|)  (edge opposite i not strict max).
T3: same as T2 but only for 3-cycles whose edge pq is a maximal entry of Z.
usage: fresh2.py n R p0 Lmax T seed"""
import sys, random, itertools
from collections import Counter
sys.path.insert(0, __import__('os').path.dirname(__file__))
from load import mutate, Mx

n, R, p0, L, T, seed = sys.argv[1:7]; n, R, L, T, seed = int(n), int(R), int(L), int(T), int(seed); p0 = float(p0)
random.seed(seed)
V = list(range(n))
cnt = Counter(); ex = {}


def note(k, v):
    cnt[k] += 1
    if k not in ex:
        ex[k] = v


for t in range(T):
    A = [[0] * n for _ in V]
    for a in V:
        for b in range(a + 1, n):
            w = 0 if random.random() < p0 else random.randint(1, R)
            A[a][b] = w; A[b][a] = -w
    # path counts
    P = [[0] * n for _ in V]
    for a in reversed(V):
        P[a][a] = 1
        for b in range(a + 1, n):
            P[a][b] = sum(A[a][c] * P[c][b] for c in range(a + 1, b + 1))
    s = random.randint(1, n - 1)
    allowed = random.sample(V, s)
    w = []
    for _ in range(random.randint(1, L)):
        c = [x for x in allowed if not w or x != w[-1]]
        if not c:
            break
        w.append(random.choice(c))
    Z = A
    for x in w:
        Z = mutate(Z, x)
    S = set(w); F = [v for v in V if v not in S]
    m = Mx(Z)
    cnt['tests'] += 1
    for u, v in itertools.combinations(F, 2):
        if Z[u][v] < 0:
            note('T1 backward arrow', (A, w, u, v))
        if Z[u][v] > P[u][v]:
            note('T1 exceeds paths', (A, w, u, v))
    for i in F:
        for p, q in itertools.combinations([x for x in V if x != i], 2):
            if (Z[p][q] > 0 and Z[q][i] > 0 and Z[i][p] > 0) or (Z[p][q] < 0 and Z[q][i] < 0 and Z[i][p] < 0):
                cnt['3cyc thru fresh'] += 1
                if abs(Z[p][q]) > max(abs(Z[p][i]), abs(Z[q][i])):
                    note('T2 opposite strict max (#S in pq=%d)' % ((p in S) + (q in S)), (A, w, i, p, q))
                    if abs(Z[p][q]) == m:
                        note('T3 max entry opposite strict max', (A, w, i, p, q))
print(sys.argv[1:])
for k in sorted(cnt, key=str):
    print(k, cnt[k], ex.get(k, ''))
