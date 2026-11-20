import sys, random; sys.path.insert(0, '.'); sys.path.insert(0, '/home/bepis/math/quiver-mutation')
from user_v2_sim import *
import mutation_acyclic as MA
def dom_sign(U):
    c = [[-x for x in row] for row in mat_mul(inv_unitri(U), T(U))]
    import numpy as np; rts = np.roots(charpoly(c))
    r = max(rts, key=lambda z: abs(z)); return complex(r)
B = MA.from_upper([1, 2, -2, 0, -2, 2]); order = (1, 3, 0, 2); U = companion(B, order); n = 4
print("FN Q B =", B); print("order", order, "U =", U, "dominant eigenvalue", dom_sign(U))
bv, _ = beacon(U, mpf('1.12')); print("beacon", [mp.nstr(x, 6) for x in bv])
res = user_run(U)
for (i, j, a, old, new) in res['steps']: print("  step: C_%d <- ±s_{C_%d}(C_%d), pairing %d, height %.4f -> %.4f" % (i, j, i, a, old, new))
print("final C", res['C'], "heights", ["%.4f" % h for h in res['heights']])
print("pairings", res['pairing']); print("Gram", res['G'], "tri", res['tri']); print("R", res['R'], "acyclic", res['R_acyclic'])
cr = cert_report(U, res['C'], window=2)
for m, rows, sc, viol in cr['attempts']: print("  m=%d rows=%s signs=%s StOk-viol=%s" % (m, rows, sc, viol))
# rank-4: split false YES by sign of the dominant eigenvalue
random.seed(11); pos = neg = 0; ex = None; tried = 0
while tried < 60:
    b = [random.randint(-3, 3) for _ in range(6)]; Bq = MA.from_upper(b)
    if MA.is_acyclic(Bq) or not MA.is_connected(Bq): continue
    if MA.decide(Bq).answer != 'NO': continue
    tried += 1
    for o in MA.lambda_classes(Bq):
        Uq = companion(Bq, o); r = user_run(Uq, max_steps=500)
        if 'error' not in r and r['R_acyclic']:
            d = dom_sign(Uq)
            if d.real > 0: pos += 1; ex = ex or (b, o, d)
            else: neg += 1
print("rank-4 false YES: dominant eigenvalue positive:", pos, " negative:", neg, " example with positive:", ex)
