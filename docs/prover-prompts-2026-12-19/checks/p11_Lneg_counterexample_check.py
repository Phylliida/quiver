# Check of the prover's claim (#quiverproofs 2026-12-20): L < 0 does not imply a stall witness. Root Q: l -> x, l -> y,
# x -> r, y -> r, l -> r (labels l=0, x=1, y=2, r=3), B = mu_x mu_y Q, X = S_x, Y = S_y. In the contraction
# perp(X) = (l -> y -> r, l => r) we compute f(Psi^-k e_y) = z_l - z_r and chi_A(Y, sigma^2 Y); in B we count TLP
# classes (exact, tlp_rank4) to see that the mixed classes (x high, y low) are TLP.
import itertools, sys
from fractions import Fraction
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/prover-prompts-2026-12-19/checks')
from tlp_orders import mut, orient, tup, lin_proper
from tlp_conj2 import tp_ok
from p10_alternating import tlp_rank4
def euler(arr, n): return [[(1 if i == j else 0) - arr.get((i, j), 0) for j in range(n)] for i in range(n)]
def inv(M):
    n = len(M); A = [[Fraction(M[i][j]) for j in range(n)] + [Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[p] = A[p], A[c]
        A[c] = [v / A[c][c] for v in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0: A[r] = [a - A[r][c] * b for a, b in zip(A[r], A[c])]
    return [row[n:] for row in A]
mm = lambda A, B: [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
mv = lambda A, v: [sum(A[i][k] * v[k] for k in range(len(v))) for i in range(len(A))]
if __name__ == '__main__':
    # contraction: vertices (l, y, r) = (0, 1, 2), arrows l->y, y->r, l->r (2)
    E = euler({(0, 1): 1, (1, 2): 1, (0, 2): 2}, 3); Et = [list(r) for r in zip(*E)]
    Psi = [[-x for x in row] for row in mm(inv(E), Et)]; Minv = inv(Psi)
    z = [0, 1, 0]; seq = []
    for k in range(6): seq.append(z[0] - z[2]); z = mv(Minv, z)
    print('f(Psi^-k Y), k = 0..5:', [int(s) for s in seq])
    print('recurrence u_{k+2} = 6u_{k+1} - u_k:', all(seq[k + 2] == 6 * seq[k + 1] - seq[k] for k in range(4)))
    y = [0, 1, 0]; s2y = mv(mm(Psi, Psi), y)
    print('chi_A(Y, sigma^2 Y) =', sum(y[i] * E[i][j] * s2y[j] for i in range(3) for j in range(3)))
    n = 4; Q = [[0] * n for _ in range(n)]
    for (u, v) in [(0, 1), (0, 2), (1, 3), (2, 3), (0, 3)]: Q[u][v], Q[v][u] = 1, -1
    B = mut(mut(Q, 1), 2); seen = {}
    for O in itertools.permutations(range(n)):
        a = orient(B, O)
        if a in seen: continue
        seen[a] = (lin_proper(tup(B), a), tp_ok(B, list(O)) and tlp_rank4(B, list(O)), O)
    print('B =', B)
    print('classes', len(seen), 'LP', sum(v[0] for v in seen.values()), 'TLP', sum(v[1] for v in seen.values()))
    for a, (lp, t, O) in seen.items():
        if t: print('  TLP order', O, 'cuts', sorted((i, j) for i in range(n) for j in range(n) if B[i][j] > 0 and O.index(j) < O.index(i)))
