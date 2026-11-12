"""Which n=3 instances of a1 did not stabilise? Check whether B0 is wild (spectral radius of Phi > 1)."""
import sys, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/audit2/code')
from alib2 import *
import a1_lemmaD as A

rnd = random.Random(103); n = 3; out = {'wild_nostab': 0, 'nonwild_nostab': 0, 'wild_stab': 0, 'nonwild_stab': 0}
for tr in range(150):
    B0 = random_acyclic(n, rnd)
    U0 = companion(B0, (0, 1, 2)); Phi = mp.matrix(coxeter(U0))
    wild = max(abs(e) for e in mp.eig(Phi, left=False, right=False)) > 1 + 1e-9
    s = [rnd.randrange(n) for _ in range(rnd.randint(1, 14))]
    def W(m, sign):
        path = (list(range(n)) if sign > 0 else list(range(n - 1, -1, -1))) * m + s
        B, C = [r[:] for r in B0], eye(n)
        for k in path: B, C = mutate_ext(B, C, k)
        P = eye(n); Ph = coxeter(U0); Phi_i = inv_int(Ph)
        for _ in range(m): P = mat_mul(Phi_i if sign > 0 else Ph, P)
        return mat_mul(P, C)
    stab = all(W(18, sg) == W(19, sg) == W(20, sg) for sg in (1, -1))
    out[('wild_' if wild else 'nonwild_') + ('stab' if stab else 'nostab')] += 1
print(out)
