# Coordinator check (2026-12-20): the (--) mixed minimum (1,4,2,4,1,2); exceptionality, minimality, both end identities.
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end
from fractions import Fraction
from itertools import product
import random
rng = random.Random(5)
n = 6
arrows = [(0, 1), (2, 1), (2, 1), (0, 4), (3, 4), (3, 5), (3, 5)]
def q(x): return sum(v*v for v in x) - sum(x[t]*x[h] for t, h in arrows)
F = lambda x: x[0] - x[1]
G = lambda x: x[4] - x[3]
k = (1, 4, 2, 4, 1, 2)
print('q(k)', q(k), 'F', F(k), 'G', G(k), 'End(k)', dim_end(k, arrows, rng))
cands = [x for x in product(range(14), repeat=6) if sum(x) < 14 and F(x) < 0 and G(x) < 0 and q(x) == 1]
exc = [x for x in cands if dim_end(x, arrows, rng) == 1]
print('smaller two-sign q=1 candidates', len(cands), 'exceptional among them', exc)
# Euler matrix E with chi(x,y) = x^T E y
E = [[int(i == j) for j in range(n)] for i in range(n)]
for t, h in arrows: E[t][h] -= 1
def chi(x, y): return sum(x[i]*E[i][j]*y[j] for i in range(n) for j in range(n))
B1 = (0, 2, 1, 0, 0, 0); Z0 = (0, 3, 2, 0, 0, 0)
print('q(B1)', q(B1), 'q(Z0)', q(Z0), 'chi(B1,Z0)', chi(B1, Z0), 'F(Z0)', F(Z0), 'F(B1)', F(B1))
Zhat0 = tuple(z - chi(B1, Z0)*b for z, b in zip(Z0, B1))
print('Zhat0', Zhat0)
# -E^{-1} F^T : solve E v = -F^T
import copy
def solve(M, rhs):
    A = [[Fraction(x) for x in row] + [Fraction(r)] for row, r in zip(M, rhs)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[p] = A[p], A[c]
        pv = A[c][c]; A[c] = [x/pv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]; A[r] = [a - f*b for a, b in zip(A[r], A[c])]
    return tuple(int(row[n]) for row in A)
Fv = (1, -1, 0, 0, 0, 0)
lhs = solve(E, [-f for f in Fv])
print('-E^-1 F^T', lhs, ' minus (A/a1)Zhat0 + (-F(B1))B1 =', tuple(l - (3*z + (-F(B1))*b) for l, z, b in zip(lhs, Zhat0, B1)))
ET = [list(r) for r in zip(*E)]
Gv = (0, 0, 0, -1, 1, 0)
rhsG = solve(ET, [-g for g in Gv])
print('-E^-T G^T', rhsG)
C5 = (0, 0, 0, 2, 0, 1)
for C5 in [(0, 0, 0, 2, 0, 1), (0, 0, 0, 1, 0, 2)]:
    print('C5 cand', C5, 'q', q(C5), 'G', G(C5), 'remainder after 3*(-e3):', tuple(r - 3*(-int(i == 3)) for i, r in enumerate(rhsG)))
