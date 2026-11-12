"""c-vector reformulation of the strong fresh-vertex conjecture (T2).
A acyclic on n vertices, principal coefficients: extended (2n x n) matrix [B; I]; random reduced word; C = bottom.
For p,q with c_p > 0 > c_q:  (1) sign of b_pq;  (2) for every s with (c_p)_s>0 and (c_q)_s<0:
|b_pq| <= max((c_p)_s, |c_q|_s).  Also checks T2 directly on the quiver with one extra frozen source i
(row r >= 0 random) to confirm the reduction.  usage: cvec.py n R p0 L T seed"""
import sys, random
from collections import Counter
n, R, p0, L, T, seed = sys.argv[1:7]; n, R, L, T, seed = int(n), int(R), int(L), int(T), int(seed); p0 = float(p0)
random.seed(seed)
cnt = Counter(); ex = {}


def note(k, v):
    cnt[k] += 1
    if k not in ex:
        ex[k] = v


def mut_ext(Bt, k, nm):
    """Bt: list of rows, len N >= nm, columns nm (mutable), skew on top nm x nm. mutate at k<nm."""
    N = len(Bt)
    C = [row[:] for row in Bt]
    for i in range(N):
        for j in range(nm):
            if i == k or j == k:
                C[i][j] = -Bt[i][j]
            else:
                a, b = Bt[i][k], Bt[k][j]
                if a > 0 and b > 0:
                    C[i][j] = Bt[i][j] + a * b
                elif a < 0 and b < 0:
                    C[i][j] = Bt[i][j] - a * b
    return C


for _ in range(T):
    B = [[0] * n for _ in range(n)]
    for a in range(n):
        for b in range(a + 1, n):
            x = 0 if random.random() < p0 else random.randint(1, R)
            B[a][b] = x; B[b][a] = -x
    r = [random.choice([0, 0, 1, 1, 2, 3]) for _ in range(n)]
    Bt = [row[:] for row in B] + [[1 if i == j else 0 for j in range(n)] for i in range(n)] + [r[:]]
    w = []
    for _ in range(random.randint(1, L)):
        w.append(random.choice([x for x in range(n) if not w or x != w[-1]]))
    for x in w:
        Bt = mut_ext(Bt, x, n)
    Bm = Bt[:n]; Cm = [[Bt[n + a][b] for a in range(n)] for b in range(n)]  # Cm[b] = c-vector of column b
    rowi = Bt[2 * n]
    cnt['seeds'] += 1
    # check linearity of the frozen source row: rowi == r . c_b
    for b in range(n):
        if rowi[b] != sum(r[a] * Cm[b][a] for a in range(n)):
            note('frozen row != r.C (reduction broken)', (B, r, w))
    pos = [b for b in range(n) if all(x >= 0 for x in Cm[b])]
    neg = [b for b in range(n) if all(x <= 0 for x in Cm[b])]
    if len(pos) + len(neg) != n:
        note('sign-coherence fail', (B, w))
    for p in pos:
        for q in neg:
            cnt['pos-neg pairs'] += 1
            cnt['sign b_pq=%d' % ((Bm[p][q] > 0) - (Bm[p][q] < 0))] += 1
            for s in range(n):
                if Bm[p][q] > 0 and Cm[p][s] > 0 and Cm[q][s] < 0:
                    cnt['(p,q,s) triples'] += 1
                    if abs(Bm[p][q]) > max(Cm[p][s], -Cm[q][s]):
                        note('c-vector inequality FAIL', (B, w, p, q, s, Bm[p][q], Cm[p], Cm[q]))
    # direct T2 on quiver with frozen source i (index n)
    for p in range(n):
        for q in range(n):
            if p == q:
                continue
            bpq, bqi, bip = Bm[p][q], -rowi[q], rowi[p]
            if bpq > 0 and bqi > 0 and bip > 0:
                cnt['3-cycles thru frozen source'] += 1
                if bpq > max(bqi, bip):
                    note('T2 FAIL (frozen source)', (B, r, w, p, q))
print(sys.argv[1:])
for k in sorted(cnt):
    print(k, cnt[k], ex.get(k, ''))
