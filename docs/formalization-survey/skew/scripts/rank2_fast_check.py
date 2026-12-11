"""SKEWAFF4 numerical check of the fast rank-2 descent (numerical evidence only; the proofs are in Lean).
Rank-2 GCM [[2,-a],[-b,2]], symmetrizer D=(b,a), simple roots e1,e2, generic positive heights h1,h2.
For all positive pairs (x,y) of positive real roots with (x,y) > 0 it checks:
 (1) every R2 path (all lowering moves explored) ends obtuse and all ends have the same height product;
 (2) pq >= 4: the lowering move is unique at every positive state;
 (3) wild pq >= 5: a continuation into a positive state shrinks Psi = h_a h_b by a factor < 2/3;
     finite pq <= 3: at most 3 steps;
 (4) affine pq = 4: w = 2x - qy, v = px - 2y are radical, qv = 2w, the jump m* = min(floor(h(x)/-h(w)),
     floor(h(y)/-h(v))) followed by <= 2 explicit moves gives an end of R2, and m* < max height / h_min;
 (5) the fast algorithm (jump if pq = 4, else the generic loop) returns an end of R2."""
import random
from fractions import Fraction as Fr
from math import floor


def setup(a, b, h1, h2, depth):
    D = (b, a)
    A = [[2, -a], [-b, 2]]
    form = lambda u, v: sum(D[i] * A[i][j] * u[i] * v[j] for i in range(2) for j in range(2))
    def refl(r, v):
        l = form(r, r) // 2
        c = form(r, v)
        assert c % l == 0
        return (v[0] - (c // l) * r[0], v[1] - (c // l) * r[1])
    roots = {(1, 0), (0, 1)}
    fr = list(roots)
    for _ in range(depth):
        new = []
        for v in fr:
            for s in [(1, 0), (0, 1)]:
                w = refl(s, v)
                if w[0] >= 0 and w[1] >= 0 and w not in roots:
                    roots.add(w); new.append(w)
        fr = new
    h = lambda v: v[0] * h1 + v[1] * h2
    cop = lambda r, v: form(r, v) // (form(r, r) // 2)
    return form, refl, roots, h, cop


def check(a, b, h1, h2, depth, stats):
    form, refl, roots, h, cop = setup(a, b, h1, h2, depth)
    npos = lambda v: v if h(v) > 0 else (-v[0], -v[1])
    sub = lambda u, k, v: (u[0] - k * v[0], u[1] - k * v[1])
    hmin = min(h1, h2)
    def moves(x, y):
        """lowering moves from the positive pair (x, y): list of new pairs"""
        out = []
        p, q = cop(x, y), cop(y, x)
        if abs(h(y) - p * h(x)) < h(y):
            out.append((x, npos(sub(y, p, x))))
        if abs(h(x) - q * h(y)) < h(x):
            out.append((npos(sub(x, q, y)), y))
        return out
    def ends(x, y, t, H0):
        if form(x, y) <= 0:
            return [(x, y, t)]
        ms = moves(x, y)
        assert ms, "stuck"
        p, q = cop(x, y), cop(y, x)
        if p * q >= 4:
            assert len(ms) == 1, "two lowering moves with pq >= 4"
        res = []
        for (x2, y2) in ms:
            if p * q >= 5 and form(x2, y2) > 0:
                assert h(x2) * h(y2) < Fr(2, 3) * h(x) * h(y), "Psi not shrinking"
            res += ends(x2, y2, t + 1, H0)
        return res
    def loop(x, y, F):
        t = 0
        while form(x, y) > 0 and t < F:
            x, y = moves(x, y)[0]
            t += 1
        return x, y, t
    def aff(x, y):
        p, q = cop(x, y), cop(y, x)
        w = (2 * x[0] - q * y[0], 2 * x[1] - q * y[1])
        v = (p * x[0] - 2 * y[0], p * x[1] - 2 * y[1])
        for r in [w, v]:
            assert form(r, x) == 0 and form(r, y) == 0
        assert (q * v[0], q * v[1]) == (2 * w[0], 2 * w[1])
        if h(w) > 0:
            y2, x2 = aff(y, x)
            return x2, y2
        assert h(w) < 0
        m = min(floor(Fr(h(x)) / -h(w)), floor(Fr(h(y)) / -h(v)))
        assert m < max(h(x), h(y)) / hmin
        stats['maxm'] = max(stats['maxm'], m)
        X = (x[0] + m * w[0], x[1] + m * w[1]); Y = (y[0] + m * v[0], y[1] + m * v[1])
        Z = sub(Y, p, X)
        if h(Z) > 0:
            return X, Z
        Y2 = (-Z[0], -Z[1])
        return npos(sub(X, q, Y2)), Y2
    pos = [r for r in roots]
    for x in pos:
        for y in pos:
            if x == y or form(x, y) <= 0:
                continue
            stats['pairs'] += 1
            H0 = max(h(x), h(y))
            es = ends(x, y, 0, H0)
            prods = {h(e[0]) * h(e[1]) for e in es}
            assert len(prods) == 1, "end products differ"
            p, q = cop(x, y), cop(y, x)
            T = max(e[2] for e in es)
            if p * q <= 3:
                assert T <= 3
            elif p * q >= 5:
                assert Fr(3, 2) ** (T - 1) < (Fr(H0) / hmin) ** 2 or T <= 1
            stats['maxT'][p * q >= 5] = max(stats['maxT'][p * q >= 5], T)
            if p * q == 4:
                r = aff(x, y)
            else:
                r = loop(x, y, 10 ** 6)[:2]
            assert form(r[0], r[1]) <= 0
            assert (r[0], r[1]) in {(e[0], e[1]) for e in es}, "fast end is not an R2 end"


random.seed(4)
stats = {'pairs': 0, 'maxm': 0, 'maxT': {False: 0, True: 0}}
for (a, b) in [(1, 1), (1, 2), (2, 1), (1, 3), (3, 1), (2, 2), (1, 4), (4, 1), (1, 5), (5, 1), (2, 3), (3, 3), (2, 5)]:
    depth = 14 if a * b == 4 else (7 if a * b >= 5 else 6)
    for _ in range(6):
        h1 = Fr(random.randint(1, 997), random.randint(1, 97)); h2 = Fr(random.randint(1, 997), random.randint(1, 97))
        check(a, b, h1, h2, depth, stats)
print(stats)
print("all checks passed")
