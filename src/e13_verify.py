"""Independent big-integer check of the congruence certificate written by e13_congruence.gp:  g^T U1 g == U2, det g = ±1."""
import sys, re
from fractions import Fraction
def parse(s):
    rows = s.strip().strip('[]').split(';')
    return [[int(x) for x in r.split(',')] for r in rows]
txt = open(sys.argv[1]).read()
m = {k: parse(v) for k, v in re.findall(r'(U1|U2|g) = (\[.*?\])', txt, re.S)}
U1, U2, g = m['U1'], m['U2'], m['g']
n = len(g)
def mul(A, B): return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def tr(A): return [list(r) for r in zip(*A)]
def det(A):
    A = [[Fraction(x) for x in r] for r in A]; d = Fraction(1)
    for i in range(len(A)):
        p = next((r for r in range(i, len(A)) if A[r][i] != 0), None)
        if p is None: return 0
        if p != i: A[i], A[p] = A[p], A[i]; d = -d
        d *= A[i][i]
        for r in range(i + 1, len(A)):
            f = A[r][i] / A[i][i]
            for c in range(i, len(A)): A[r][c] -= f * A[i][c]
    return d
print("U1 =", U1); print("U2 =", U2)
print("max digits of g entries:", max(len(str(abs(x))) for r in g for x in r))
print("det g =", det(g))
print("g^T U1 g == U2 :", mul(mul(tr(g), U1), g) == U2)
# skew parts are the exchange matrices
B = lambda U: [[U[i][j] - U[j][i] for j in range(n)] for i in range(n)]
print("B1 = U1-U1^T =", B(U1)); print("B2 = U2-U2^T =", B(U2))
