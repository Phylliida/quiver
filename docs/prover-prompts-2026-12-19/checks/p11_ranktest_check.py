# Checks for P11-REGULAR "A rank test for simple endpoints":
# (a) diamond 01(1),02(2),13(2),23(1): Coxeter polynomial (z^2-7z+1)(z^2+z+1), S1 and S2 regular;
# (b) random acyclic quivers with x, y nonadjacent, I∩B, A∩J nonempty, u ∈ A\J, A∩B empty: the witness vector on
#     {r, u, s} in the contracted quiver has Tits form 1 and satisfies both strict signs (1).
import random, sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
from p11_K_example_check import setup, phi, inv, ap, regular
import numpy as np
E = setup(4, {(0,1):1,(0,2):2,(1,3):2,(2,3):1}); P = phi(E); Pi = inv(P)
print('diamond charpoly:', np.round(np.poly(np.array(P, dtype=float))).astype(int).tolist(), ' expected', np.polymul([1,-7,1],[1,1,1]).tolist())
print('S1, S2 regular:', regular(P, Pi, [0,1,0,0]), regular(P, Pi, [0,0,1,0]))
rng = random.Random(7); tried = ok = 0
while tried < 3000:
    n = rng.randint(5, 8); arr = {}
    for i in range(n):
        for j in range(i + 1, n):
            if rng.random() < 0.45: arr[(i, j)] = rng.randint(1, 3)
    x, y = rng.sample(range(n), 2)
    if (x, y) in arr or (y, x) in arr: continue
    out = lambda v: {w: arr[(v, w)] for w in range(n) if (v, w) in arr}
    inn = lambda v: {w: arr[(w, v)] for w in range(n) if (w, v) in arr}
    a, i_, b, j = out(x), inn(x), inn(y), out(y)
    IB = set(i_) & set(b); AJ = set(a) & set(j); AmJ = set(a) - set(j)
    if not IB or not AJ or not AmJ or set(a) & set(b): continue
    r, s, u = min(IB), min(AJ), min(AmJ); tried += 1
    # contracted quiver arrows among r, u, s: direct arrows + shortcuts through x and y
    def carr(p, q):
        return arr.get((p, q), 0) + i_.get(p, 0) * a.get(q, 0) + b.get(p, 0) * j.get(q, 0)
    d, c = carr(r, u), carr(r, s); e = carr(u, s) - carr(s, u)
    m = c + d * max(e, 0); ku = d * m + max(-e, 0); k = {r: m, u: ku, s: 1}
    verts = [r, u, s]
    tits = sum(v * v for v in k.values()) - sum(carr(p, q) * k[p] * k[q] for p in verts for q in verts if p != q)
    sgn1 = sum(a.get(v, 0) * k[v] for v in verts) > sum(i_.get(v, 0) * k[v] for v in verts)
    sgn2 = sum(b.get(v, 0) * k[v] for v in verts) > sum(j.get(v, 0) * k[v] for v in verts)
    ok += (tits == 1 and sgn1 and sgn2)
print('witness checks: %d/%d (Tits form 1 and both strict signs)' % (ok, tried))
