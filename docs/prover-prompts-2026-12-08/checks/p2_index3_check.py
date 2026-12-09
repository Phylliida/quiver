"""Coordinator check (NOT a proof) of astraprover's braid-index-3 uniqueness argument.
(1) trace formula tr(a^u b^v a^w b^e) = 2 - (u+w)(v+e) + e*u*v*w under a->[[1,1],[0,1]], b->[[1,0],[-1,1]];
(2) canonical braids D^(2q) a^(p-2q) and D^p have |tr| <= 2;
(3) brute force |u|,|v|,|w| <= R: no nondegenerate flype word (BM conditions) whose closure has 2 or 3 components with
    the link data of an algebraic link (2 comps: a 2-strand component with self-writhe p odd >= 3, linking l with l = 2q < p
    or l = p; 3 comps: pure, linking numbers with the minimum attained twice) has |tr| <= 2."""
import itertools
def mat(g, k):
    import numpy as np
    A = [[1, 1], [0, 1]] if g == 'a' else [[1, 0], [-1, 1]]
    Ai = [[1, -1], [0, 1]] if g == 'a' else [[1, 0], [1, 1]]
    M = [[1, 0], [0, 1]]; X = A if k > 0 else Ai
    for _ in range(abs(k)): M = [[sum(M[i][t] * X[t][j] for t in range(2)) for j in range(2)] for i in range(2)]
    return M
def mul(A, B): return [[sum(A[i][t] * B[t][j] for t in range(2)) for j in range(2)] for i in range(2)]
def tr(word):
    M = [[1, 0], [0, 1]]
    for g, k in word: M = mul(M, mat(g, k))
    return M[0][0] + M[1][1]
R = 14
ok = all(tr([('a', u), ('b', v), ('a', w), ('b', e)]) == 2 - (u + w) * (v + e) + e * u * v * w
         for u in range(-6, 7) for v in range(-6, 7) for w in range(-6, 7) for e in (1, -1))
print('(1) trace formula:', ok)
D = [('a', 1), ('b', 1), ('a', 1)]
can = [abs(tr(D * (2 * q) + [('a', p - 2 * q)])) <= 2 for p in range(3, 16, 2) for q in range(1, (p + 1) // 2)] + \
      [abs(tr(D * p)) <= 2 for p in range(3, 16, 2)]
print('(2) canonical braids |tr| <= 2:', all(can))
def link_data(u, v, w, e):
    pos = [0, 1, 2]; cr = []
    for g, k in [('a', u), ('b', v), ('a', w), ('b', e)]:
        i = 0 if g == 'a' else 1
        for _ in range(abs(k)):
            s, t = pos[i], pos[i + 1]; cr.append((s, t, 1 if k > 0 else -1)); pos[i], pos[i + 1] = t, s
    perm = {pos[j]: j for j in range(3)}   # strand starting at s ends at position perm[s]
    comp = {}; c = 0
    for s in range(3):
        if s not in comp:
            j = s
            while j not in comp: comp[j] = c; j = perm[j]
            c += 1
    self_w = [0] * c; lk = {}
    for s, t, sg in cr:
        a, b = comp[s], comp[t]
        if a == b: self_w[a] += sg
        else: k = tuple(sorted((a, b))); lk[k] = lk.get(k, 0) + sg
    sizes = [sum(1 for s in range(3) if comp[s] == i) for i in range(c)]
    return c, sizes, self_w, {k: x / 2 for k, x in lk.items()}
bad = []
for u, v, w in itertools.product(range(-R, R + 1), repeat=3):
    for e in (1, -1):
        if abs(v) < 2 or u in (0, e, 2 * e) or w in (0, e, 2 * e) or len({u, w, v + e}) < 3: continue
        c, sizes, sw, lk = link_data(u, v, w, e)
        if c == 3:
            L = sorted(lk.values())
            if L[0] > 0 and L[0] == L[1] and abs(tr([('a', u), ('b', v), ('a', w), ('b', e)])) <= 2: bad.append((u, v, w, e, 'c3'))
        elif c == 2:
            i2 = sizes.index(2); p = sw[i2]; l = list(lk.values())[0]
            if p >= 3 and p % 2 == 1 and l >= 2 and l == int(l) and ((l % 2 == 0 and l < p) or l == p):
                if abs(tr([('a', u), ('b', v), ('a', w), ('b', e)])) <= 2: bad.append((u, v, w, e, 'c2', p, l))
print(f'(3) |u|,|v|,|w| <= {R}: nondegenerate flype words with algebraic link data and |tr| <= 2: {bad[:10]} (count {len(bad)})')
