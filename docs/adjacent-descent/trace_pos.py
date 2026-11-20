import sys; sys.path.insert(0, '.'); sys.path.insert(0, '/home/bepis/math/quiver-mutation')
from user_v2_sim import *
import mutation_acyclic as MA, numpy as np
def show(name, b, order):
    B = MA.from_upper(b); U = companion(B, order); n = len(B)
    c = [[-x for x in row] for row in mat_mul(inv_unitri(U), T(U))]
    rho = max(np.roots(charpoly(c)), key=abs)
    print("=====", name, "b(upper) =", b, "order", order); print("U =", U, " dominant eigenvalue %.4f" % rho.real, "charpoly", charpoly(c))
    bv, _ = beacon(U, mpf('1.12')); print("beacon", [mp.nstr(x, 5) for x in bv])
    res = user_run(U)
    for (i, j, a, old, new) in res['steps']: print("  step: C_%d <- ±s_{C_%d}(C_%d) [pairing %d]  height %.4f -> %.4f" % (i, j, i, a, old, new))
    print("final C", res['C'], "heights", ["%.4f" % h for h in res['heights']])
    print("pairings", res['pairing']); print("Gram", res['G'], "triangular:", res['tri'] is not None)
    print("user R", res['R'], "acyclic:", res['R_acyclic'])
    cr = cert_report(U, res['C'], window=2)
    for m, rows, sc, viol in cr['attempts']: print("  m=%d rows=%s signs=%s" % (m, rows, sc))
    # Coxeter polynomial invariant: does the acyclic R (user's quiver) have the same Coxeter polynomial as U?
    Rq = [[res['R'][j][i] for j in range(n)] for i in range(n)]
    if MA.is_acyclic(Rq):
        perm = None
        for p in itertools.permutations(range(n)):
            if all(Rq[p[a]][p[b2]] >= 0 for a in range(n) for b2 in range(a + 1, n)): perm = p; break
        UR = companion(Rq, perm); cR = [[-x for x in row] for row in mat_mul(inv_unitri(UR), T(UR))]
        print("  Coxeter polynomial of user's acyclic R:", charpoly(cR), " vs U:", charpoly(c))
show("FN Q (not mutation-acyclic)", [1, 2, -2, 0, -2, 2], (1, 3, 0, 2))
show("rank-4 NO instance", [-3, 2, 0, -3, 3, 3], (2, 1, 3, 0))
