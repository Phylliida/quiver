"""Bounded-time decision procedure for mutation-acyclicity.

decide(B) answers whether the quiver with skew-symmetric integer matrix B
(b_ij > 0 means b_ij arrows i -> j) is mutation equivalent to an acyclic quiver.

This is decideMA' of lean/QuiverMutation/DecideExp.lean. Its correctness is
proved in Lean from one published theorem (Speyer-Thomas, arXiv:1203.0277,
Thm 1.4). Every loop has a bound fixed in advance, but the default bound X is
astronomically large: this shows decidability, it is not a practical solver.
With a smaller X the YES answers are still correct; the NO answers are only
proved for the default X.
"""
from itertools import permutations, product


def mutate(B, k):
    n = len(B)
    return tuple(tuple(-B[i][j] if k in (i, j) else
                       B[i][j] + max(B[i][k], 0) * max(B[k][j], 0)
                       - max(-B[i][k], 0) * max(-B[k][j], 0)
                       for j in range(n)) for i in range(n))


def reachable(B, K):
    """All quivers reached from B by mutations that keep every |b_ij| <= K."""
    seen, todo = {B}, [B]
    while todo:
        M = todo.pop()
        for k in range(len(M)):
            N = mutate(M, k)
            if N not in seen and all(abs(x) <= K for row in N for x in row):
                seen.add(N)
                todo.append(N)
    return seen


def form(S, x, y):
    """x^T S y."""
    return sum(x[i] * S[i][j] * y[j] for i in range(len(x)) for j in range(len(y)))


def matmul(X, Y):
    return [[sum(X[i][k] * Y[k][j] for k in range(len(Y))) for j in range(len(Y[0]))]
            for i in range(len(X))]


def reflection_product(A, vs):
    """s_{v_1} s_{v_2} ... s_{v_n}, where s_v(x) = x - (v, x) v is the matrix I - v (vA)."""
    n = len(A)
    P = [[int(i == j) for j in range(n)] for i in range(n)]
    for v in vs:
        vA = [sum(v[i] * A[i][j] for i in range(n)) for j in range(n)]
        P = matmul(P, [[int(i == j) - v[i] * vA[j] for j in range(n)] for i in range(n)])
    return P


def is_real_root(A, v):
    """Is v in W.{e_1..e_n}? Apply simple reflections that lower the height."""
    n = len(v)
    v = [-x for x in v] if max(v) <= 0 else list(v)
    if min(v) < 0:
        return False
    while sum(v) >= 1:
        if v.count(1) == 1 and v.count(0) == n - 1:
            return True
        Av = [sum(A[i][j] * v[j] for j in range(n)) for i in range(n)]
        i = next((i for i in range(n) if Av[i] > 0), None)
        if i is None:
            return False
        v[i] -= Av[i]
    return False


def box(lo, hi, m):
    """All integer m-tuples with entries in [lo, hi], generated lazily."""
    if m == 0:
        yield ()
        return
    for x in range(lo, hi + 1):
        for rest in box(lo, hi, m - 1):
            yield (x,) + rest


def decide(B, X=None):
    B = tuple(map(tuple, B))
    n = len(B)
    assert all(B[i][j] == -B[j][i] for i in range(n) for j in range(n))
    beta = max(abs(x) for row in B for x in row)
    if X is None:
        X = (n + beta + 2) ** (5 * (n + 3) ** 4)
    R = reachable(B, max(beta, 2))
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    simples = [[int(i == j) for j in range(n)] for i in range(n)]

    # Certificates: an acyclic B0 with b0_ij >= 0 for i < j, and c-vectors r_1..r_n.
    for upper in box(0, X, len(pairs)):
        B0 = [[0] * n for _ in range(n)]
        for (i, j), b in zip(pairs, upper):
            B0[i][j], B0[j][i] = b, -b
        A = [[2 if i == j else -abs(B0[i][j]) for j in range(n)] for i in range(n)]
        coxeter = reflection_product(A, simples)
        roots = [v for v in box(-X, X, n) if is_real_root(A, v)]
        for rs in product(roots, repeat=n):
            # Speyer-Thomas: positive vectors first, same-sign pairs obtuse,
            # product of reflections = Coxeter element.
            pos = [min(r) >= 0 for r in rs]
            if pos != sorted(pos, reverse=True):
                continue
            if any(pos[a] == pos[b] and form(A, rs[a], rs[b]) > 0
                   for a in range(n) for b in range(a + 1, n)):
                continue
            if reflection_product(A, rs) != coxeter:
                continue
            # The seed's quiver is C^T B0 C; is it a relabelling of some M in R?
            P = [[form(B0, ra, rb) for rb in rs] for ra in rs]
            for M in R:
                if any(all(M[s[a]][s[b]] == P[a][b] for a in range(n) for b in range(n))
                       for s in permutations(range(n))):
                    return True
    return False
