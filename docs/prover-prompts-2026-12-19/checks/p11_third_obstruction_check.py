# Coordinator check (2026-12-20): a NO instance with quasi-simple endpoints where (C) fails in every hereditary basis.
# Quiver: 0->1 (2 arrows), 0->3, 1->2 (3 arrows), 1->3; X = (0,1,0,1), Y = (0,3,1,0).
import sys
from fractions import Fraction
from itertools import product
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_nonsimple_regular_check import inv, mul


def main():
    n = 4
    arrows = [(0, 1), (0, 1), (0, 3), (1, 2), (1, 2), (1, 2), (1, 3)]
    E = [[int(i == j) for j in range(n)] for i in range(n)]
    for t, h in arrows:
        E[t][h] -= 1
    chi = lambda x, y: sum(x[i] * E[i][j] * y[j] for i in range(n) for j in range(n))
    X, Y = [0, 1, 0, 1], [0, 3, 1, 0]
    print('q(X)', chi(X, X), 'q(Y)', chi(Y, Y), 'chi(X,Y)', chi(X, Y), 'chi(Y,X)', chi(Y, X))
    assert chi(X, X) == chi(Y, Y) == 1 and chi(X, Y) == chi(Y, X) == 0
    ET = [list(r) for r in zip(*E)]
    Phi = [[-x for x in row] for row in mul(inv(E), ET)]
    Phinv = [[-x for x in row] for row in mul(inv(ET), E)]
    for name, v in (('X', X), ('Y', Y)):
        for M in (Phi, Phinv):
            w = v[:]
            for _ in range(30):
                w = [sum(M[i][j] * w[j] for j in range(n)) for i in range(n)]
                assert min(w) >= 0 and max(w) > 0, (name, w)
        IP = [[Fraction(int(i == j) + Phi[i][j]) for j in range(n)] for i in range(n)]
        A = [row[:] + [Fraction(x)] for row, x in zip(IP, v)]
        for c in range(n):
            p = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[p] = A[p], A[c]
            pv = A[c][c]; A[c] = [x / pv for x in A[c]]
            for r in range(n):
                if r != c and A[r][c] != 0:
                    f = A[r][c]; A[r] = [a - f * b for a, b in zip(A[r], A[c])]
        W = [row[n] for row in A]
        print(name, 'regular (30 steps both ways); (I+Phi)^-1 =', [str(x) for x in W])
        assert any(x.denominator != 1 for x in W)
    # perpendicular lattice: brute-force all small integer solutions and compare with (p, 3p+8q, 3q, 3p)
    sols = [w for w in product(range(-12, 13), repeat=4) if chi(list(w), X) == 0 and chi(Y, list(w)) == 0]
    param = {(p, 3 * p + 8 * q, 3 * q, 3 * p) for p in range(-4, 5) for q in range(-4, 5)}
    assert all(s in param for s in sols), [s for s in sols if s not in param][:3]
    b1, b2 = [1, 3, 0, 3], [0, 8, 3, 0]
    EH = [[chi(a, b) for b in (b1, b2)] for a in (b1, b2)]
    F = [chi(X, b) for b in (b1, b2)]
    G = [chi(b, Y) for b in (b1, b2)]
    print('E_H', EH, 'F', F, 'G', G)
    assert EH == [[1, -19], [0, 1]] and F == [3, -1] and G == [-6, 3]
    Ei = [[1, 19], [0, 1]]
    nrm = lambda r: sum(r[i] * Ei[i][j] * r[j] for i in range(2) for j in range(2))
    print('invariant norms', nrm(F), nrm(G))
    assert (nrm(F), nrm(G)) == (-47, -297)
    # (C) in a hereditary basis with 19 arrows 1->2 needs ab >= ceil(47/17), cd >= ceil(297/17)
    minF = min(a * b for a in range(1, 60) for b in range(1, 60) if a * a + b * b - 19 * a * b == -47)
    minG = min(a * b for a in range(1, 400) for b in range(1, 400) if a * a + b * b - 19 * a * b == -297)
    print('min ab with norm -47:', minF, ' min cd with norm -297:', minG, ' sum', minF + minG, '> 19')
    assert minF + minG > 19
    print('NO: F = 3p - q < 0 and G = -6p + 3q < 0 have no solution with p, q >= 0')
    print('OK')


if __name__ == '__main__':
    main()
