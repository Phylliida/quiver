"""c-vector utilities: extended exchange matrix (B over C) as list of lists (2n x n)."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../forks/code'))
from fk import mat, from_mat, nverts

def ext_init(q):
    n = nverts(q)
    A = mat(q, n)
    return [row[:] for row in A] + [[1 if i == j else 0 for j in range(n)] for i in range(n)]

def ext_mutate(E, k):
    m = len(E); n = len(E[0])
    F = [row[:] for row in E]
    for i in range(m):
        for j in range(n):
            if i == k or j == k:
                F[i][j] = -E[i][j]
            else:
                a, b = E[i][k], E[k][j]
                if a > 0 and b > 0:
                    F[i][j] = E[i][j] + a * b
                elif a < 0 and b < 0:
                    F[i][j] = E[i][j] - a * b
    return F

def B_of(E):
    n = len(E[0])
    return from_mat([row[:] for row in E[:n]])

def cvecs(E):
    n = len(E[0])
    return [tuple(E[n + i][j] for i in range(n)) for j in range(n)]  # column j = c-vector j

def euler(q):
    """Euler form matrix U for acyclic q in some topological order: chi(x,y) = x^T U y with U_ii = 1,
    U_ij = -b_ij if b_ij > 0 (i->j arrows: Ext^1(S_i,S_j) has dim b_ij), else 0."""
    n = nverts(q); A = mat(q, n)
    return [[1 if i == j else (-A[i][j] if A[i][j] > 0 else 0) for j in range(n)] for i in range(n)]

def chi(U, x, y):
    n = len(U)
    return sum(x[i] * U[i][j] * y[j] for i in range(n) for j in range(n))
