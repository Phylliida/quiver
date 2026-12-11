"""SKEWAFF3 sanity check of the symmetrizable rank-2 macro lemmas (numerical evidence only).
Rank-2 GCM [[2,-a],[-b,2]], symmetrizer D=(b,a)/g, simple roots e1,e2, positive heights h1,h2.
Checks for all positive pairs (x,y) among positive real roots up to a depth:
 (1) the rank-2 descent (DSteps, height strictly decreasing) ends at an obtuse pair (NoStuck) of which x,y
     are nonnegative integer combinations with determinant +-1;
 (2) F3': not thick and h(x)<=h(y)  =>  h(x) < h(y)/2;
 (3) F2': not thick, h(s)<=h(y), p=<s^v,y>>0  =>  h(y) > p h(s);
 (4) the template macro y -> |y - a x| can raise h(y) (counterexample count)."""
import random
from fractions import Fraction as F
from math import gcd

def run(a, b, h1, h2, depth=7):
    D = (b, a)  # D A symmetric: d1*a12 = -b*a... use D=(b,a): b*(-a) = a*(-b)
    A = [[2, -a], [-b, 2]]
    def form(u, v):
        return sum(D[i] * A[i][j] * u[i] * v[j] for i in range(2) for j in range(2))
    def refl(r, v):
        l = form(r, r) // 2
        c = form(r, v)
        assert c % l == 0
        k = c // l
        return (v[0] - k * r[0], v[1] - k * r[1])
    roots = {(1, 0), (0, 1)}
    frontier = list(roots)
    for _ in range(depth):
        new = []
        for v in frontier:
            for s in [(1, 0), (0, 1)]:
                w = refl(s, v)
                if w[0] >= 0 and w[1] >= 0 and w not in roots:
                    roots.add(w); new.append(w)
        frontier = new
    h = lambda v: v[0] * h1 + v[1] * h2
    cop = lambda r, v: form(r, v) // (form(r, r) // 2)
    def descend(x, y):
        while True:
            if form(x, y) <= 0:
                return x, y
            moved = False
            for (u, v, swap) in [(x, y, False), (y, x, True)]:
                w = refl(u, v)
                if h(w) < 0: w = (-w[0], -w[1])
                if h(w) < h(v):
                    if swap: x = w
                    else: y = w
                    moved = True; break
            if not moved:
                return None
    bad = 0; tmpl = 0; cnt = 0
    R = sorted(roots)
    for x in R:
        for y in R:
            if x == y or form(x, y) <= 0: continue
            cnt += 1
            res = descend(x, y)
            if res is None:
                bad += 1; continue
            b1, b2 = res
            det = b1[0] * b2[1] - b1[1] * b2[0]
            if abs(det) == 0 or form(b1, b2) > 0: bad += 1; continue
            co = lambda v: (F(v[0] * b2[1] - v[1] * b2[0], det), F(b1[0] * v[1] - b1[1] * v[0], det))
            px, py = co(x), co(y)
            if min(px + py) < 0 or any(c.denominator != 1 for c in px + py) or abs(px[0]*py[1]-px[1]*py[0]) != 1:
                bad += 1; continue
            thick = h(b1) * h(b2) <= h(x) * h(y) / 2
            if not thick:
                if h(x) <= h(y) and not (h(x) < h(y) / 2): bad += 1
                p = cop(x, y)
                if h(x) <= h(y) and p > 0 and not (h(y) > p * h(x)): bad += 1
            a_ = cop(x, y)
            if h(x) < h(y) and abs(h(y) - a_ * h(x)) > h(y): tmpl += 1
    return cnt, bad, tmpl

random.seed(1)
tot = [0, 0, 0]
for (a, b) in [(1,1),(1,2),(2,1),(1,3),(3,1),(2,2),(1,4),(4,1),(1,5),(5,1),(2,3),(3,2),(3,3),(1,7),(2,5)]:
    for _ in range(20):
        h1 = F(random.randint(1, 50)); h2 = F(random.randint(1, 50))
        c, bd, t = run(a, b, h1, h2, depth=6 if a*b >= 4 else 8)
        tot[0] += c; tot[1] += bd; tot[2] += t
print("pairs", tot[0], "violations", tot[1], "template-macro height raises", tot[2])
