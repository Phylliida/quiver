# Check the d_{n-1} congruences of FN Ex 10.6 (mod 3) and Ex 10.7 Fig 2 (mod 2).
import json, sympy as sp
F = json.load(open('/tmp/coq4/figs.json'))
t = sp.symbols('t')
def minors(name):
    d = F[name]; n = d['n']
    B = [[0]*n for _ in range(n)]
    for a, b in d['arrows']: B[a][b] += 1; B[b][a] -= 1
    U = sp.Matrix(n, n, lambda i, j: 1 if i == j else (-B[i][j] if i < j else 0))
    P = t*U - U.T
    res = {}
    for i in range(n):
        for j in range(n):
            M = P.copy(); M.row_del(i); M.col_del(j)
            c = sp.Poly(M.det(), t).all_coeffs()[::-1]
            res[(i, j)] = [int(x) for x in c] + [0]*(n - len(c))
    return res
def f6(c): return (c[3]+c[4]+c[5]-c[6]-c[7]) % 3 == 0
def f7(c): return (c[0]+c[3]+c[6]-c[1]-c[4]-c[7]) % 2 == 0 and (c[1]+c[4]+c[7]-c[2]-c[5]-c[8]) % 2 == 0
for name, f in [('L8', f6), ('R8', f6), ('F2aL', f7), ('F2aR', f7), ('F2bL', f7), ('F2bR', f7)]:
    m = minors(name)
    bad = [k for k, c in m.items() if not f(c)]
    print(name, 'all satisfy' if not bad else ('fails at %s: %s' % (bad[0], m[bad[0]])))
