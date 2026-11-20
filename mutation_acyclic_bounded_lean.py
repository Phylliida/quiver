"""Python transcription of lean/QuiverMutation/DecideCost.lean.

decide_c(B) returns (answer, steps): answer is the value of the Lean function `decideC B` and
steps is its step count `(decideC B).cost`. Each function below copies one Lean definition (named
in its docstring): the same loops, the same tests, the same `tick` charges. Lean proves

    decideC_correct : answer is True  <->  B is mutation-acyclic     (axiom: speyerThomas)
    decideC_cost    : steps <= (n + beta + 2)^(13 (n+3)^6)            (no axioms)

Two shortcuts, neither of which changes the answer or the step count:
* the breadth-first search stops once its set stops changing and adds the steps of the
  remaining rounds, which repeat the last one exactly;
* `X` may be passed to replace the box (n + beta + 2)^(5 (n+3)^4) (`certBox`) by a small one, for
  testing. The result is then that of the Lean definitions with this X: YES answers are still
  correct, NO answers are only proved for the default X.

Like the Lean definition, the search scans every matrix of the box for B0 and for r, and every
permutation, without stopping early. With the default X nothing with n >= 1 finishes; with
X = 1 or 2, rank n <= 2 finishes. `mutation_acyclic_bounded.py` is the pruned version.
Matrices are tuples of rows, with b_ij > 0 meaning b_ij arrows i -> j.
"""
from itertools import permutations


# ---------------------------------------------------------------------------
# Plain functions (Basic.lean, Roots.lean, Checker.lean)

def mutate(B, k):
    """`mutate` (Basic.lean)."""
    n = len(B)
    return tuple(tuple(-B[i][j] if i == k or j == k else
                       B[i][j] + max(B[i][k], 0) * max(B[k][j], 0)
                       - max(-B[i][k], 0) * max(-B[k][j], 0)
                       for j in range(n)) for i in range(n))


def max_abs(B):
    """`maxAbs` (SmallSeed.lean)."""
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


def cartan(B):
    """`cartan` (Roots.lean)."""
    n = len(B)
    return tuple(tuple(2 if i == j else -abs(B[i][j]) for j in range(n)) for i in range(n))


def mul_vec(S, v):
    """`S *ᵥ v`."""
    return tuple(sum(S[i][j] * v[j] for j in range(len(v))) for i in range(len(S)))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def bil(S, x, y):
    """`bil` (Roots.lean): x ⬝ᵥ (S *ᵥ y)."""
    return dot(x, mul_vec(S, y))


def mat_mul(P, Q):
    n = len(P)
    return tuple(tuple(sum(P[i][k] * Q[k][j] for k in range(n)) for j in range(n))
                 for i in range(n))


def refl_mat(S, v):
    """`reflMat` (Roots.lean): 1 - vecMulVec v (v ᵥ* S)."""
    n = len(v)
    vS = [sum(v[i] * S[i][j] for i in range(n)) for j in range(n)]
    return tuple(tuple(int(i == j) - v[i] * vS[j] for j in range(n)) for i in range(n))


def refl_prod(S, r):
    """`reflProd` (Roots.lean): s_{r 0} s_{r 1} ⋯ s_{r (n-1)}."""
    n = len(S)
    P = tuple(tuple(int(i == j) for j in range(n)) for i in range(n))
    for a in range(n):
        P = mat_mul(P, refl_mat(S, r[a]))
    return P


def simple(n, i):
    """`simple` (Roots.lean)."""
    return tuple(int(j == i) for j in range(n))


def coxeter(B):
    """`coxeter` (Roots.lean)."""
    n = len(B)
    return refl_prod(cartan(B), [simple(n, i) for i in range(n)])


def nonneg(v):
    return all(x >= 0 for x in v)


def nonpos(v):
    return all(x <= 0 for x in v)


def same_sign(v, w):
    return (nonneg(v) and nonneg(w)) or (nonpos(v) and nonpos(w))


def height(v):
    """`height` (Checker.lean)."""
    return sum(v)


def to_nat(z):
    """`Int.toNat`."""
    return max(z, 0)


def is_skew(B):
    n = len(B)
    return all(B[j][i] == -B[i][j] for i in range(n) for j in range(n))


def upper_labelled(B):
    n = len(B)
    return all(B[i][j] >= 0 for i in range(n) for j in range(n) if i < j)


# ---------------------------------------------------------------------------
# Functions with steps (DecideCost.lean). Each returns (value, steps).

def any_f(s, w, p):
    """`anyF`: scan all of s (no early stop); producing an element costs w steps."""
    val, steps = False, 0
    for a in s:
        v, c = p(a)
        val = val or v
        steps += w + c
    return val, steps


def iter_c(f, k, a):
    """`iterC`: k rounds of f (with the fixed-point shortcut)."""
    steps = 0
    for j in range(k):
        b, c = f(a)
        steps += c
        if b == a:
            return a, steps + (k - j - 1) * c
        a = b
    return a, steps


def root_descent_c(S, fuel, v):
    """`rootDescentC`."""
    n = len(v)
    steps = 0
    while fuel > 0:
        fuel -= 1
        steps += 3 * n * n + n
        if any(v == simple(n, i) for i in range(n)):
            return True, steps
        Sv = mul_vec(S, v)
        i = next((i for i in range(n) if Sv[i] > 0), None)
        if i is None:
            return False, steps
        steps += 2 * n
        v = mul_vec(refl_mat(S, simple(n, i)), v)
    return False, steps


def is_real_root_c(S, v):
    """`isRealRootC`."""
    n = len(v)
    if nonneg(v):
        val, c = root_descent_c(S, to_nat(height(v)), v)
    elif nonpos(v):
        w = tuple(-x for x in v)
        val, c = root_descent_c(S, to_nat(height(w)), w)
    else:
        val, c = False, 0
    return val, 5 * n + c


def check_base(n):
    """`checkBase`."""
    return (2 * n * n + 2 * n * n + 2 * n * n + n * n * (6 * n + 2 * n * n + 2)
            + n * n * (2 * n + 1) + 2 * (n * n + n * (4 * n * n + 2 * n * n * n)) + n * n
            + n * n * (2 * n * n + 2 * n + 1))


def check_c(B0, r, sigma, B):
    """`checkC` (the certificate ⟨B0, r, σ⟩ for the quiver B)."""
    n = len(B0)
    S = cartan(B0)
    steps = check_base(n)
    roots = True
    for a in range(n):  # `allC`: every root test runs
        v, c = is_real_root_c(S, r[a])
        roots = roots and v
        steps += c
    val = (is_skew(B0) and upper_labelled(B0) and roots
           and all(not same_sign(r[a], r[b]) or bil(S, r[a], r[b]) <= 0
                   for a in range(n) for b in range(n) if a != b)
           and all(not (nonpos(r[a]) and nonneg(r[b]))
                   for a in range(n) for b in range(n) if a < b)
           and refl_prod(S, r) == coxeter(B0)
           and all(B[sigma[a]][sigma[b]] == dot(r[a], mul_vec(B0, r[b]))
                   for a in range(n) for b in range(n)))
    return val, steps


def cert_search_c(X, M):
    """`certSearchC`."""
    n = len(M)
    return any_f(mat_box(n, X), n * n, lambda B0:
                 any_f(mat_box(n, X), n * n, lambda r:
                       any_f(permutations(range(n)), n, lambda sigma:
                             check_c(B0, r, sigma, M))))


def bfs_step_c(K, S):
    """`bfsStepC`."""
    n = len(next(iter(S)))
    steps = len(S) * n * (15 * n * n + len(S) * (n + 1) * (n * n) + 1)
    out = set(S)
    for M in S:
        for k in range(n):
            N = mutate(M, k)
            if in_box(N, K):
                out.add(N)
    return frozenset(out), steps


def cert_box(n, beta):
    """`certBox`."""
    return (n + beta + 2) ** (5 * (n + 3) ** 4)


def decide_c(B, X=None):
    """`decideC`: returns (answer, steps)."""
    B = tuple(map(tuple, B))
    n = len(B)
    assert is_skew(B)
    if X is None:
        X = cert_box(n, max_abs(B))
    steps = 3 * n * n + 5 * (n + 3) ** 4 + 12
    K = max(max_abs(B), 2)
    R, c = iter_c(lambda S: bfs_step_c(K, S), (2 * K + 1) ** (n * n) + 1, frozenset([B]))
    steps += c
    val, c = any_f(R, n * n, lambda M: cert_search_c(X, M))
    return val, steps + c


def step_bound(B):
    """The bound of `decideC_cost`."""
    return (len(B) + max_abs(B) + 2) ** (13 * (len(B) + 3) ** 6)
