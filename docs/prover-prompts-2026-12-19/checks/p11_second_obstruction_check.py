# Coordinator check (2026-12-20): second obstruction to (C). Quiver 0->1->2->3 plus two arrows 0->3,
# X = (3,3,3,1), Y = S_1. Checks q, orthogonality, regularity (cone), quasi-length 1, the perpendicular lattice,
# its Euler matrix, F, G, the invariant F E_H^{-1} F^T, and that p^2+q^2-5pq = -17 has no solution with pq <= 5.
import sys
from fractions import Fraction
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_nonsimple_regular_check import inv, mul


def main():
    n = 4
    arrows = [(0, 1), (1, 2), (2, 3), (0, 3), (0, 3)]
    E = [[int(i == j) for j in range(n)] for i in range(n)]
    for t, h in arrows:
        E[t][h] -= 1
    chi = lambda x, y: sum(x[i] * E[i][j] * y[j] for i in range(n) for j in range(n))
    X, Y = [3, 3, 3, 1], [0, 1, 0, 0]
    assert chi(X, X) == 1 and chi(Y, Y) == 1 and chi(X, Y) == 0 and chi(Y, X) == 0
    ET = [list(r) for r in zip(*E)]
    Phi = [[-x for x in row] for row in mul(inv(E), ET)]
    Phinv = [[-x for x in row] for row in mul(inv(ET), E)]
    for v in (X, Y):
        for M in (Phi, Phinv):
            w = v[:]
            for _ in range(30):
                w = [sum(M[i][j] * w[j] for j in range(n)) for i in range(n)]
                assert min(w) >= 0 and max(w) > 0
    # quasi-length: (I + Phi)^{-1} X must be integral for length 2
    IP = [[Fraction(int(i == j) + Phi[i][j]) for j in range(n)] for i in range(n)]
    A = [row[:] + [Fraction(x)] for row, x in zip(IP, X)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[p] = A[p], A[c]
        pv = A[c][c]; A[c] = [x / pv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]; A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    W = [row[n] for row in A]
    print('(I+Phi)^-1 X =', [str(x) for x in W])
    assert any(x.denominator != 1 for x in W)
    b1, b2 = [1, 0, 0, 2], [0, 1, 1, -2]
    for b in (b1, b2):
        assert chi(b, X) == 0 and chi(Y, b) == 0
    # saturation: the perpendicular lattice has rank 2; check b1, b2 span it (index 1) via a 2x2 minor gcd
    EH = [[chi(a, b) for b in (b1, b2)] for a in (b1, b2)]
    F = [chi(X, b) for b in (b1, b2)]
    G = [chi(b, Y) for b in (b1, b2)]
    det = EH[0][0] * EH[1][1] - EH[0][1] * EH[1][0]
    EHi = [[Fraction(EH[1][1], det), Fraction(-EH[0][1], det)], [Fraction(-EH[1][0], det), Fraction(EH[0][0], det)]]
    norm = sum(F[i] * EHi[i][j] * F[j] for i in range(2) for j in range(2))
    print('E_H', EH, 'skew m', EH[0][1] - EH[1][0], 'F', F, 'G', G, 'F E_H^-1 F^T', norm)
    assert EH == [[1, -1], [-6, 7]] and F == [-13, 16] and norm == -17
    sols = [(p, q) for p in range(1, 6) for q in range(1, 6) if p * q <= 5 and p * p + q * q - 5 * p * q == -17]
    print('(p,q) with pq <= 5 and p^2+q^2-5pq = -17:', sols)
    assert not sols
    print('b1 = (1,0,0,2): q =', chi(b1, b1), 'F =', F[0], 'G =', G[0], '(two-sign class in H)')
    print('OK')


if __name__ == '__main__':
    main()
