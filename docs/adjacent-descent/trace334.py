import sys; sys.path.insert(0, '.'); sys.path.insert(0, '/home/bepis/math/quiver-mutation')
from user_v2_sim import *
import mutation_acyclic as MA
B = [[0, 3, -4], [-3, 0, 3], [4, -3, 0]]    # 1->2 (3), 2->3 (3), 3->1 (4)
order = (0, 1, 2); U = companion(B, order); n = 3
print("B =", B); print("U =", U)
c = [[-x for x in row] for row in mat_mul(inv_unitri(U), T(U))]; print("c = -U^-1 U^T =", c, " charpoly", charpoly(c))
bv, _ = beacon(U, mpf('1.12')); print("beacon =", [mp.nstr(x, 6) for x in bv])
A = [[U[i][j] + U[j][i] for j in range(n)] for i in range(n)]; print("A = U+U^T =", A)
res = user_run(U)
print("initial C = e_i with signs; heights:", [mp.nstr(sum(bv[k]*(1 if k==i else 0) for k in range(n)),6) for i in range(n)])
for (i, j, a, old, new) in res['steps']: print("step: reflect C_%d in C_%d, (C_i,C_j)=%d, height %.5f -> %.5f" % (i, j, a, old, new))
C = res['C']; print("final C =", C, " heights", ["%.5f" % h for h in res['heights']])
print("pairings (C_i,C_j) =", res['pairing'])
ht = lambda v: sum(v[k]*bv[k] for k in range(n))
for i in range(n):
    for j in range(n):
        if i != j and res['pairing'][i][j] > 0:
            a = res['pairing'][i][j]; r = [C[i][k] - a*C[j][k] for k in range(n)]
            print("  positive pair (%d,%d), alpha=%d: |h(s_Cj Ci)| = %.5f vs h(C_i) = %.5f" % (i, j, a, float(abs(ht(r))), float(ht(C[i]))))
print("Gram chi_U(C_a,C_b) =", res['G'], " triangular in some order:", res['tri'])
print("user's R =", res['R'], " acyclic:", res['R_acyclic'])
def markov(M):
    return M[0][1]**2 + M[1][2]**2 + M[2][0]**2 - M[0][1]*M[1][2]*M[2][0]
Rs = [[res['R'][j][i] for j in range(n)] for i in range(n)]
print("Markov constant: B ->", markov(B), "; R ->", markov(Rs))
cr = cert_report(U, C, window=3)
for m, rows, sc, viol in cr['attempts']: print("  m=%d rows=%s signs=%s StOk-violation=%s" % (m, rows, sc, viol))
