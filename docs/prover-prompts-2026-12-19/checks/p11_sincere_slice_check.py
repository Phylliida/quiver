# Coordinator check (2026-12-20): for random connected acyclic quivers of infinite type, the first slice b at which
# every preprojective row Psi^{-b}[P_i] (Psi = -E^{-1}E^T) is strictly positive, compared with 4d^2 + d.
import random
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


def connected(n, edges):
    seen, stack = {0}, [0]
    while stack:
        u = stack.pop()
        for a, b in edges:
            for x, y in ((a, b), (b, a)):
                if x == u and y not in seen:
                    seen.add(y); stack.append(y)
    return len(seen) == n


def is_psd_type(E):
    # finite type iff the symmetrized form is positive definite; test via all small vectors is costly, so use
    # Sylvester's criterion on S = E + E^T
    n = len(E)
    S = [[E[i][j] + E[j][i] for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        M = [row[:k] for row in S[:k]]
        # determinant by fraction elimination
        A = [[Fraction(x) for x in row] for row in M]
        det = Fraction(1)
        for c in range(k):
            p = next((r for r in range(c, k) if A[r][c] != 0), None)
            if p is None:
                return False
            if p != c:
                A[c], A[p] = A[p], A[c]; det = -det
            det *= A[c][c]
            for r in range(c + 1, k):
                f = A[r][c] / A[c][c]
                A[r] = [a - f * b for a, b in zip(A[r], A[c])]
        if det <= 0:
            return False
    return True


def main():
    rng = random.Random(2026)
    worst, tested = 0, 0
    for trial in range(400):
        d = rng.randint(3, 7)
        edges = []
        for i in range(d):
            for j in range(i + 1, d):
                if rng.random() < 0.4:
                    edges.append((i, j, rng.choice([1, 1, 1, 2])))
        if not connected(d, [(a, b) for a, b, _ in edges]):
            continue
        E = [[int(i == j) for j in range(d)] for i in range(d)]
        for a, b, w in edges:
            E[a][b] -= w
        if is_psd_type(E):
            continue  # Dynkin: finite list instead
        Ei = inv(E)
        ET = [list(r) for r in zip(*E)]
        Psi_inv = [[-x for x in row] for row in mul(inv(ET), E)]  # Psi^{-1} = -E^{-T} E
        P = [list(r) for r in zip(*inv(ET))]  # rows = [P_i]^T, P_i = E^{-T} e_i as columns
        cols = [[inv(ET)[r][i] for r in range(d)] for i in range(d)]
        b, first = 0, None
        while b <= 4 * d * d + d + 5:
            if all(all(x > 0 for x in c) for c in cols):
                first = b
                break
            cols = [[sum(Psi_inv[r][k] * c[k] for k in range(d)) for r in range(d)] for c in cols]
            assert all(all(x >= 0 for x in c) for c in cols)
            b += 1
        assert first is not None and first <= 4 * d * d + d, (d, edges, first)
        worst = max(worst, first)
        tested += 1
    print('tested', tested, 'non-Dynkin connected quivers (d = 3..7); max first all-sincere slice', worst, 'OK')


if __name__ == '__main__':
    main()
