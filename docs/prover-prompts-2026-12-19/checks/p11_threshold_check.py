# Coordinator check (2026-12-21) of two prover claims for the branch family a -> t_j ->^{m_j} w, a -> v -> e,
# q arrows w -> e, F = a - v, G = T e - w.
# (1) M = sum m_j^2 >= 4: K = q u * U + V (U preprojective on the star with u = dim U_w, V = identity on v -> e)
#     is exceptional with v = e = 1, a = 0, w = q u^2; checked on the 2-Kronecker star (U = (n, n+1)).
#     Subset version: t_j = q m_j on J, w = q M.
# (2) Regularity monotonicity: if tau^k e_x >= 0 for all k (S_x regular) in Q, the same holds in any Q' obtained by
#     adding arrows (and vertices) with Q' connected of infinite type. Random test, |k| <= 30.
import sys
import random
from fractions import Fraction
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end


def qform(x, arrows):
    return sum(y * y for y in x) - sum(x[s] * x[h] for s, h in arrows)


def part1():
    rng = random.Random(3)
    out = []
    # order (a, v, e, w, t); arrows a->v, v->e, a->t, t=>w (2), q x (w->e)
    for qq in (1, 2):
        arrows = [(0, 1), (1, 2), (0, 4), (4, 3), (4, 3)] + [(3, 2)] * qq
        for n in (1, 2, 3):
            u = n + 1
            K = (0, 1, 1, qq * u * u, qq * u * n)
            if sum(K) > 40:
                continue
            assert qform(K, arrows) == 1 and dim_end(K, arrows, rng) == 1, (qq, K)
            out.append((qq, K, 'G<0 for T <', qq * u * u))
    # subset version: two unit branches, q = 2: (a, v, e, w, t1, t2) = (0, 1, 1, 4, 2, 2)
    arrows = [(0, 1), (1, 2), (0, 4), (4, 3), (0, 5), (5, 3), (3, 2), (3, 2)]
    K = (0, 1, 1, 4, 2, 2)
    assert qform(K, arrows) == 1 and dim_end(K, arrows, rng) == 1
    out.append((2, K, 'two unit branches, w = qM'))
    for row in out:
        print('  exceptional:', row)
    print('part 1 OK')


def inv(M):
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] + [Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        piv = A[c][c]
        A[c] = [x / piv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [[int(A[i][n + j]) for j in range(n)] for i in range(n)]


def mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def euler(n, arrows):
    E = [[int(i == j) for j in range(n)] for i in range(n)]
    for s, h in arrows:
        E[s][h] -= 1
    return E


def regular(n, arrows, x, K=30):
    E = euler(n, arrows)
    Ei = inv(E)
    ET = [list(r) for r in zip(*E)]
    tau = [[-v for v in row] for row in mul(Ei, ET)]
    taui = inv(tau)
    for M in (tau, taui):
        v = [int(i == x) for i in range(n)]
        for _ in range(K):
            v = [sum(M[i][k] * v[k] for k in range(n)) for i in range(n)]
            if min(v) < 0:
                return False
            if max(v) > 10 ** 60:
                break
    return True


def connected(n, arrows):
    adj = {i: set() for i in range(n)}
    for s, h in arrows:
        adj[s].add(h); adj[h].add(s)
    seen, st = {0}, [0]
    while st:
        for j in adj[st.pop()]:
            if j not in seen:
                seen.add(j); st.append(j)
    return len(seen) == n


def infinite_type(n, arrows):
    # positive definite symmetric Euler form <=> finite type
    S = [[2 * int(i == j) for j in range(n)] for i in range(n)]
    for s, h in arrows:
        S[s][h] -= 1; S[h][s] -= 1
    for k in range(1, n + 1):
        sub = [row[:k] for row in S[:k]]
        d = Fraction(1)
        A = [[Fraction(x) for x in r] for r in sub]
        for c in range(k):
            p = next((r for r in range(c, k) if A[r][c] != 0), None)
            if p is None:
                return True
            if p != c:
                A[c], A[p] = A[p], A[c]; d = -d
            d *= A[c][c]
            for r in range(c + 1, k):
                f = A[r][c] / A[c][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
        if d <= 0:
            return True
    return False


def part2(trials=300, seed=11):
    rng = random.Random(seed)
    tested = 0
    for _ in range(trials):
        n = rng.choice([3, 4])
        arrows = [(i, j) for i in range(n) for j in range(i + 1, n) for _ in range(rng.choice([0, 1, 2, 3]))]
        if not connected(n, arrows) or not infinite_type(n, arrows):
            continue
        cand = [x for x in range(n) if regular(n, arrows, x)]
        if not cand:
            continue
        x = rng.choice(cand)
        # add arrows and possibly one new vertex (appended last, arrows into it from random old vertices)
        n2, arr2 = n, list(arrows)
        for _ in range(rng.randint(1, 3)):
            i, j = sorted(rng.sample(range(n), 2))
            arr2.append((i, j))
        if rng.random() < 0.5:
            n2 = n + 1
            for i in rng.sample(range(n), rng.randint(1, 2)):
                arr2.append((i, n))
        if not connected(n2, arr2) or not infinite_type(n2, arr2):
            continue
        assert regular(n2, arr2, x), (n, arrows, x, n2, arr2)
        tested += 1
    print('part 2: regular simples stay regular after adding arrows/vertices:', tested, 'cases OK')


if __name__ == '__main__':
    part1()
    part2()
