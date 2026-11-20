"""Exact Python transcription of the decision procedure `decideSimpleC`
(lean/QuiverMutation/SimpleComputable.lean), which is Algorithm 1 of
writeup/simple-decidability.tex.

    decide_simple_c(B)  ==  decideSimpleC B

Each function copies one Lean definition, named in its docstring, with the same tests in the same
order (the root test picks the first index, as `List.find?` does, and stops when its fuel runs out).
Lean proves

    decideSimpleC_iff : decideSimpleC B = true  <->  MutationAcyclic B      (axiom: speyerThomas)

for skew-symmetric B. The bound XNall(n, beta) is a closed-form natural number (249 digits for
n = 3, beta = 1), so with the default bound nothing with n >= 1 finishes. `bound=` replaces
max(XNall, 2) by a small number for testing; then the result is the same search in a smaller box
(YES answers stay correct, NO answers are only proved for the default bound).
Matrices are tuples of rows, b_ij > 0 meaning b_ij arrows i -> j.
"""
from itertools import permutations
from math import factorial


# ---------------------------------------------------------------------------
# Basic.lean, Boxes.lean, SmallSeed.lean

def mutate(B, k):
    """`mutate`."""
    n = len(B)
    pos = lambda x: max(x, 0)
    return tuple(tuple(-B[i][j] if i == k or j == k else
                       B[i][j] + pos(B[i][k]) * pos(B[k][j]) - pos(-B[i][k]) * pos(-B[k][j])
                       for j in range(n)) for i in range(n))


def is_skew(B):
    """`IsSkew`."""
    n = len(B)
    return all(B[j][i] == -B[i][j] for i in range(n) for j in range(n))


def upper_labelled(B):
    """`UpperLabelled`."""
    n = len(B)
    return all(B[i][j] >= 0 for i in range(n) for j in range(n) if i < j)


def max_abs(B):
    """`maxAbs`."""
    return max((abs(x) for row in B for x in row), default=0)


def in_box(M, K):
    """`M ∈ matBox n K`."""
    return all(abs(x) <= K for row in M for x in row)


def mat_box(n, K):
    """The elements of `matBox n K`, generated lazily."""
    def entries(m):
        if m == 0:
            yield ()
            return
        for x in range(-K, K + 1):
            for rest in entries(m - 1):
                yield (x,) + rest
    for e in entries(n * n):
        yield tuple(e[i * n:(i + 1) * n] for i in range(n))


# ---------------------------------------------------------------------------
# DecideExp.lean: the breadth-first search inside a box

def bfs_step(K, S):
    """`bfsStep`."""
    n = len(next(iter(S)))
    out = set(S)
    for M in S:
        for k in range(n):
            N = mutate(M, k)
            if in_box(N, K):
                out.add(N)
    return frozenset(out)


def reach(K, B):
    """`reach`: `(2K+1)^(n*n) + 1` rounds of `bfs_step` from `{B}` (stopping early at the fixed
    point, which every later round repeats)."""
    n = len(B)
    S = frozenset([B])
    for _ in range((2 * K + 1) ** (n * n) + 1):
        T = bfs_step(K, S)
        if T == S:
            break
        S = T
    return S


# ---------------------------------------------------------------------------
# Roots.lean and Checker.lean: the certificate check

def cartan(B):
    """`cartan`."""
    n = len(B)
    return tuple(tuple(2 if i == j else -abs(B[i][j]) for j in range(n)) for i in range(n))


def mul_vec(S, v):
    """`S *ᵥ v`."""
    return tuple(sum(S[i][j] * v[j] for j in range(len(v))) for i in range(len(S)))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def bil(S, x, y):
    """`bil`: x ⬝ᵥ (S *ᵥ y)."""
    return dot(x, mul_vec(S, y))


def simple(n, i):
    """`simple`."""
    return tuple(int(j == i) for j in range(n))


def refl_mat(S, v):
    """`reflMat`: 1 - vecMulVec v (v ᵥ* S)."""
    n = len(v)
    vS = [sum(v[i] * S[i][j] for i in range(n)) for j in range(n)]
    return tuple(tuple(int(i == j) - v[i] * vS[j] for j in range(n)) for i in range(n))


def mat_mul(P, Q):
    n = len(P)
    return tuple(tuple(sum(P[i][k] * Q[k][j] for k in range(n)) for j in range(n))
                 for i in range(n))


def refl_prod(S, r):
    """`reflProd`: s_{r 0} s_{r 1} ⋯ s_{r (n-1)}."""
    n = len(S)
    P = tuple(tuple(int(i == j) for j in range(n)) for i in range(n))
    for a in range(n):
        P = mat_mul(P, refl_mat(S, r[a]))
    return P


def coxeter(B):
    """`coxeter`."""
    n = len(B)
    return refl_prod(cartan(B), [simple(n, i) for i in range(n)])


def nonneg(v):
    """`Nonneg`."""
    return all(x >= 0 for x in v)


def nonpos(v):
    """`Nonpos`."""
    return all(x <= 0 for x in v)


def same_sign(v, w):
    """`SameSign`."""
    return (nonneg(v) and nonneg(w)) or (nonpos(v) and nonpos(w))


def height(v):
    """`height`."""
    return sum(v)


def root_descent(S, fuel, v):
    """`rootDescent`."""
    n = len(v)
    while True:
        if fuel == 0:
            return False
        if any(v == simple(n, i) for i in range(n)):
            return True
        Sv = mul_vec(S, v)
        i = next((i for i in range(n) if 0 < Sv[i]), None)
        if i is None:
            return False
        v = mul_vec(refl_mat(S, simple(n, i)), v)
        fuel -= 1


def is_real_root_b(S, v):
    """`isRealRootB`."""
    if nonneg(v):
        return root_descent(S, max(height(v), 0), v)
    if nonpos(v):
        w = tuple(-x for x in v)
        return root_descent(S, max(height(w), 0), w)
    return False


def check(B0, r, sigma, B):
    """`Certificate.check` for the certificate ⟨B0, r, σ⟩ and the quiver B."""
    n = len(B0)
    S = cartan(B0)
    return (is_skew(B0) and upper_labelled(B0)
            and all(is_real_root_b(S, r[a]) for a in range(n))
            and all(not same_sign(r[a], r[b]) or bil(S, r[a], r[b]) <= 0
                    for a in range(n) for b in range(n) if a != b)
            and all(not (nonpos(r[a]) and nonneg(r[b]))
                    for a in range(n) for b in range(n) if a < b)
            and refl_prod(S, r) == coxeter(B0)
            and all(B[sigma[a]][sigma[b]] == dot(r[a], mul_vec(B0, r[b]))
                    for a in range(n) for b in range(n)))


def cert_search(K, M):
    """`certSearch`: is there a certificate for M with entries in [-K, K]?"""
    n = len(M)
    return any(check(B0, r, sigma, M)
               for B0 in mat_box(n, K) for r in mat_box(n, K)
               for sigma in permutations(range(n)))


# ---------------------------------------------------------------------------
# SmallSeed.lean, SmallWild.lean, SimpleComputable.lean: the closed-form bound

def sub1(n):
    """`n - 1` in ℕ."""
    return max(n - 1, 0)


def wT(n, b):
    return n + n * (1 + b) ** n


def cBN(n, b):
    return n * (1 + b) ** n + (1 + b) ** n + 1


def cCN(n, b):
    return factorial(n) * cBN(n, b) ** n


def KcN(n, b):
    return n * (1 + b) * cCN(n, b) * (1 + n * cCN(n, b)) ** sub1(n)


def KgInvN(n, b):
    return (1 + n * (1 + b) * cCN(n, b)) ** sub1(n) * (n * cCN(n, b))


def wBN(n, b):
    return n ** 3 * (1 + b) * (n * (1 + b) ** (2 * n)) ** 2


def etaInvN(n, b):
    return ((1 + 2 * wBN(n, b) * cCN(n, b)) ** sub1(n) * (n * cCN(n, b))
            * (wBN(n, b) * cCN(n, b) * (1 + n * cCN(n, b)) ** sub1(n)))


def XN(n, b):
    """`XN`."""
    T = wT(n, b)
    return (2 * (n * (1 + b) ** n) * KcN(n, b) * (2 * etaInvN(n, T) + 2)
            * (KgInvN(n, T) * KgInvN(n, b) + 1))


def XNall(n, b):
    """`XNall`: the maximum of max(XN k b, wT k b) over k <= n."""
    return max(max(XN(k, b), wT(k, b)) for k in range(n + 1))


# ---------------------------------------------------------------------------
# The procedure

def decide_simple_c(B, bound=None):
    """`decideSimpleC`: some quiver reached inside the box max(β, 2) has a certificate with
    entries at most max(XNall n β, 2)."""
    B = tuple(map(tuple, B))
    n = len(B)
    assert is_skew(B)
    beta = max_abs(B)
    X = max(XNall(n, beta), 2) if bound is None else bound
    return any(cert_search(X, M) for M in reach(max(beta, 2), B))
