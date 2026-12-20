# Check of the prover example (#quiverproofs 2026-12-20): path 0->1->2->3->4 plus 0=>4 (multiplicity 3).
# (a) S1, S2, S3 regular (Phi^{+-m} of the class stays nonnegative and nonzero for m = 1..40);
# (b) in the contracted quiver 0->2->4, 0=>4 (3), S2 is regular as well;
# (c) brute force over real Schur-type classes: the only K = (k0..k4) with k1 = k0, k3 = k4 (maps on 0->1, 3->4
#     invertible), chi(K,K) = 1, chi(S1,K) < 0, chi(K,S3) < 0, entries <= 12. Necessary conditions only: real roots
#     other than S2 pass them (e.g. (1,1,4,3,3)) but are not exceptional, since k2 > k0, k4 gives nonzero maps
#     S2 -> K -> S2 (the prover's Happel-Ringel argument).
from fractions import Fraction
import itertools
def setup(n, arrows):
    E = [[(1 if i == j else 0) - arrows.get((i, j), 0) for j in range(n)] for i in range(n)]
    return E
def inv(M):
    n = len(M); A = [[Fraction(x) for x in r] + [Fraction(int(i == j)) for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[p] = A[p], A[c]
        pv = A[c][c]; A[c] = [x / pv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0: f = A[r][c]; A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return [r[n:] for r in A]
def mm(A, B): return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def phi(E):
    ET = [list(r) for r in zip(*E)]; return [[-x for x in r] for r in mm(inv(E), ET)]
def ap(M, v): return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(v))]
def regular(P, Pi, v, m=40):
    for Q in (P, Pi):
        w = v
        for _ in range(m):
            w = ap(Q, w)
            if any(x < 0 for x in w) or all(x == 0 for x in w): return False
    return True
E5 = setup(5, {(0,1):1,(1,2):1,(2,3):1,(3,4):1,(0,4):3}); P5 = phi(E5); P5i = inv(P5)
for i in (1, 2, 3):
    e = [int(j == i) for j in range(5)]; print('S%d regular:' % i, regular(P5, P5i, e))
E3 = setup(3, {(0,1):1,(1,2):1,(0,2):3}); P3 = phi(E3); P3i = inv(P3)
print('contracted S2 (middle) regular:', regular(P3, P3i, [0, 1, 0]))
chi = lambda x, y: sum(x[i] * E5[i][j] * y[j] for i in range(5) for j in range(5))
S1 = [0,1,0,0,0]; S3 = [0,0,0,1,0]; sols = []
for k0, k2, k4 in itertools.product(range(13), repeat=3):
    K = [k0, k0, k2, k4, k4]
    if any(K) and chi(K, K) == 1 and chi(S1, K) < 0 and chi(K, S3) < 0: sols.append(tuple(K))
print('classes passing chi(K,K)=1 and both signs (entries <= 12):', sols)
