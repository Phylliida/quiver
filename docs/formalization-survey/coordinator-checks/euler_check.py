# Coordinator sanity check (not a proof) of EULER-NOTE Theorem A:
# E(A') = M_k^dagger E(A) M_k for the left graded pre-mutation A' (Lemma 2.2(6)).
import random, sympy as sp
t = sp.symbols('t')
bar = lambda f: sp.expand(f.subs(t, 1/t))
def E(A, n):
    return sp.Matrix(n, n, lambda i, j: sp.expand((1-t)*(1 if i==j else 0) - A[j, i] + t*bar(A[i, j])))
def rand_poly():
    return sum(t**random.randint(-2, 3) for _ in range(random.choice([0, 0, 1, 1, 2, 3])))
def trial(n):
    A = sp.Matrix(n, n, lambda i, j: rand_poly())
    k = random.randrange(n); A[k, k] = 0
    Ap = sp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            if i != k and j != k: Ap[i, j] = sp.expand(A[i, j] + A[i, k]*A[k, j])
            elif i == k and j != k: Ap[i, j] = sp.expand(t*bar(A[j, k]))
            elif j == k and i != k: Ap[i, j] = bar(A[k, i])
    M = sp.eye(n)
    for j in range(n): M[k, j] = bar(A[k, j]) if j != k else -1
    Mdag = M.applyfunc(bar).T
    D = (E(Ap, n) - Mdag*E(A, n)*M).applyfunc(sp.expand)
    return D == sp.zeros(n, n)
random.seed(1)
res = [trial(random.randint(2, 5)) for _ in range(300)]
print(sum(res), "/", len(res), "trials satisfy E(A') = M^dag E(A) M")
