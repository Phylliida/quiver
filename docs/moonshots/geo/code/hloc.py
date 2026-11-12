"""Test H_loc: A acyclic, w random reduced word, Z = mu_w A.  For every oriented 3-cycle (p,q,i) of Z with
|b_pq| > max(|b_pi|,|b_qi|) ("i is the por of the triangle"): i occurs in w and, t = last occurrence,
the profile (|b_{i,w_s}| just before mutating w_s, s>t) has entries <=1 with at most one 1 (empty allowed).
Also tests H (the global version: mu_i keeps no max entry => same profile condition), i != w_last.
geo=1: only words with d(Z)=|w| (exact, small L); geo=0: all random reduced words.
usage: hloc.py n R p0 L T seed geo"""
import sys, random, itertools
from collections import Counter
sys.path.insert(0, __import__('os').path.dirname(__file__))
from load import mutate, Mx, acyclic_on

n, R, p0, L, T, seed, geo = sys.argv[1:8]
n, R, L, T, seed, geo = int(n), int(R), int(L), int(T), int(seed), int(geo); p0 = float(p0)
random.seed(seed)
V = list(range(n))
cnt = Counter(); ex = {}


def note(k, v):
    cnt[k] += 1
    if k not in ex:
        ex[k] = v


def dle(B, r, last=-1):
    if acyclic_on(B, V):
        return True
    if r == 0:
        return False
    return any(x != last and dle(mutate(B, x), r - 1, x) for x in V)


def keeps(Z, Y, m):
    return any(abs(Z[p][q]) == m and abs(Y[p][q]) >= m for p in V for q in V if p < q)


def prof_ok(i, w, Qs):
    if i not in w:
        return False, 'fresh'
    t = max(s for s in range(len(w)) if w[s] == i)
    prof = [abs(Qs[s][i][w[s]]) for s in range(t + 1, len(w))]
    ok = all(x <= 1 for x in prof) and sum(1 for x in prof if x == 1) <= 1
    return ok, tuple(min(x, 2) for x in prof)


for _ in range(T):
    A = [[0] * n for _ in V]
    for a in V:
        for b in range(a + 1, n):
            x = 0 if random.random() < p0 else random.randint(1, R)
            A[a][b] = x; A[b][a] = -x
    w = []
    for _ in range(L):
        w.append(random.choice([x for x in V if not w or x != w[-1]]))
    Qs = [A]
    for x in w:
        Qs.append(mutate(Qs[-1], x))
    Z = Qs[-1]
    if geo and dle(Z, L - 1):
        continue
    cnt['tests'] += 1
    m = Mx(Z)
    for p, q, i in itertools.permutations(V, 3):
        if p > q:
            continue
        if (Z[p][q] > 0 and Z[q][i] > 0 and Z[i][p] > 0) or (Z[p][q] < 0 and Z[q][i] < 0 and Z[i][p] < 0):
            if abs(Z[p][q]) > max(abs(Z[p][i]), abs(Z[q][i])):
                cnt['por triangles'] += 1
                ok, pr = prof_ok(i, w, Qs)
                if not ok:
                    note('H_loc FAIL ' + str(pr)[:30], (A, w, (p, q, i)))
    for i in V:
        if i == w[-1]:
            continue
        if not keeps(Z, mutate(Z, i), m):
            cnt['nonkeep'] += 1
            ok, pr = prof_ok(i, w, Qs)
            if not ok:
                note('H FAIL ' + str(pr)[:30], (A, w, i))
print(sys.argv[1:])
for k in sorted(cnt, key=str):
    print(k, cnt[k], ex.get(k, ''))
