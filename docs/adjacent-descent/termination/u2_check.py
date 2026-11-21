import sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
import tt, sympy
from mpmath import mp, mpf, nstr
U = eval(sys.argv[1]); s = mpf(sys.argv[2]); n = len(U)
x = sympy.Symbol('x'); Um = sympy.Matrix(U); c = -Um.inv() * Um.T
print('charpoly', sympy.factor(c.charpoly(x).as_expr()))
A = Um + Um.T
for fac, m in sympy.factor_list(c.charpoly(x).as_expr())[1]:
    if sympy.degree(fac, x) == 1:
        r = sympy.solve(fac, x)[0]; ns = (c - r * sympy.eye(n)).nullspace()
        for v in ns:
            v = v * sympy.lcm([sympy.fraction(t)[1] for t in v]); g = sympy.gcd(list(v)); v = v / g
            print('eigenvalue', r, 'vector', list(v), 'A(v,v)=', (v.T * A * v)[0])
mp.dps = 40
ed = tt.eigdata(U); phi = tt.beacon(ed, s)
print('rho', nstr(ed[0], 15), 'sig', tt.signature(U))
print('psi(e_j)', [nstr(t, 10) for t in phi])
for pol in ('greedy', 'first', 'last'):
    r = tt.descent(U, phi, max_steps=3000, policy=pol); print(pol, r[0], r[2])
