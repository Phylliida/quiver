# Coordinator check (2026-12-20): on 0->1->2->3->4->5 with three arrows 0->5, the classes of S_1, S_2, S_4 and the
# interval X = [1,2] stay nonnegative and nonzero under tau^k (Phi = -E^{-1}E^T) for |k| <= K, as regular classes must
# (a preprojective or preinjective class turns non-positive after finitely many steps).
from fractions import Fraction


def inv(M):
    n = len(M)
    A = [[Fraction(x) for x in row] + [Fraction(int(i == j)) for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        pv = A[c][c]
        A[c] = [x / pv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return [[int(x) for x in row[n:]] for row in A]


def mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def main(K=40):
    n = 6
    arrows = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5), (0, 5), (0, 5)]
    E = [[int(i == j) for j in range(n)] for i in range(n)]
    for t, h in arrows:
        E[t][h] -= 1
    ET = [list(r) for r in zip(*E)]
    Phi = [[-x for x in row] for row in mul(inv(E), ET)]
    Phinv = [[-x for x in row] for row in mul(inv(ET), E)]
    chi = lambda x, y: sum(x[i] * E[i][j] * y[j] for i in range(n) for j in range(n))
    classes = {'S1': [0, 1, 0, 0, 0, 0], 'S2': [0, 0, 1, 0, 0, 0], 'S4': [0, 0, 0, 0, 1, 0], 'X=[1,2]': [0, 1, 1, 0, 0, 0]}
    X, Y = classes['X=[1,2]'], classes['S4']
    print('chi(X,X)', chi(X, X), 'chi(Y,Y)', chi(Y, Y), 'chi(X,Y)', chi(X, Y), 'chi(Y,X)', chi(Y, X))
    ok = True
    for name, v in classes.items():
        for M in (Phi, Phinv):
            w = v[:]
            for k in range(K):
                w = [sum(M[i][j] * w[j] for j in range(n)) for i in range(n)]
                if min(w) < 0 or max(w) == 0:
                    ok = False
                    print(name, 'leaves the positive cone at step', k + 1, w)
                    break
        print(name, 'positive for |k| <=', K, 'max entry', max(abs(x) for x in w))
    print('OK' if ok else 'NOT REGULAR')


if __name__ == '__main__':
    main()
