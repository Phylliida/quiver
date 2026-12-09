import random, sys
from fence import *
def tsw(p, x): return p+1 if x == p else (p if x == p+1 else x)

def check_move(w, w2, k, rel):
    F, B = FQ(w); F2, B2 = FQ(w2)
    assert sorted(rel(e) for e in F) == sorted(F2), (w, w2)
    D = down_grading(w, F, B)
    E, ok = cancel(F, premut_L(F, D, k))
    # transport to F2 labels
    Et = {(rel(i), rel(j)): E[(i, j)] for i in F for j in F}
    D2 = down_grading(w2, F2, B2)
    # ungraded check
    for (i, j), c in Et.items():
        if sum(c.values()) - sum(Et[(j, i)].values()) != B2[(i, j)]:
            return 'ungraded-mismatch'
    if not ok: return 'unbalanced'
    g, h = gauge_equiv(F2, Et, D2)
    if not g: return 'not-gauge:' + str(h)
    nz = {x: v for x, v in h.items() if v != h[rel(k)] or True}
    return 'ok'

random.seed(1)
stats = Counter()
for trial in range(4000):
    nl = random.randint(2, 5); n = random.randint(3, 14)
    sigma_only = trial % 2 == 0
    w = [(True if sigma_only else random.random() < 0.6, random.randint(1, nl)) for _ in range(n)]
    for p in range(n - 2):
        a, b, c = w[p], w[p+1], w[p+2]
        if a == c and a[0] and b[0] and abs(a[1] - b[1]) == 1:
            w2 = w[:p] + [b, a, b] + w[p+3:]
            if has_prev(w, p+2):
                stats['braid ' + check_move(w, w2, p+2, lambda x, p=p: tsw(p, x) if x != p+2 else p+2)] += 1
    for p in range(n - 1):
        a, b = w[p], w[p+1]
        if a[1] == b[1] and a[0] != b[0]:
            w2 = w[:p] + [b, a] + w[p+2:]
            stats['square ' + check_move(w, w2, p+1, lambda x: x)] += 1
print(stats)
