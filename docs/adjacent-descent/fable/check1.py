import sys; sys.path.insert(0, '.')
from adjrun import *
from fractions import Fraction
D = [[1,2,2,-2,-3],[0,1,2,0,-3],[0,0,1,2,0],[0,0,0,1,-3],[0,0,0,0,1]]
E = [[1,-1,-2,0,-2,2],[0,1,-2,-1,0,1],[0,0,1,0,0,0],[0,0,0,1,-2,2],[0,0,0,0,1,-2],[0,0,0,0,0,1]]
for name, U in (('D', D), ('E', E)):
    Vb, chi, h = V_basis(U)
    print(name, 'chi_c =', chi, ' h =', h, ' dim V =', len(Vb))
    res, st, first, hist, C = run(U, cap=400, dps=300, rules=('pair','ts','icc','r3'), Vb=Vb)
    print(' result', res, st, 'first firings', first)
    for st_, mg, hmin, hmax in hist[::50]: print('   step %4d  max|G| %s  hmin %.3e  hmax %.3e' % (st_, mg, float(hmin), float(hmax)))
    print('   final max|G|', hist[-1][1], ' digits of entries', max(len(str(abs(x))) for r in C for x in r))
# evader block: is w in ker(c+1)? is psi an eigen-covector?
print('--- evader blocks')
import sympy
for U, psi in (([[1,2,2],[0,1,-2],[0,0,1]], None), ([[1,3,3],[0,1,-3],[0,0,1]], None)):
    mp.dps = 50
    c = coxeter(U); n = 3
    I = [[Fraction(int(i==j)) for j in range(n)] for i in range(n)]
    cp1 = [[c[i][j] + I[i][j] for j in range(n)] for i in range(n)]
    w = [1,1,-1]
    print(' U =', U, ' c =', [[int(x) for x in r] for r in c], ' (c+1)w =', [sum(cp1[i][j]*w[j] for j in range(n)) for i in range(n)])
    bv, lp, lm, rho = beacon(U, mpf(1), check_sign=False)
    print('  rho =', rho, ' lam+ =', [mp.nstr(x, 12) for x in lp], ' lam- =', [mp.nstr(x, 12) for x in lm])
phi = (1 + mp.sqrt(5))/2; r3 = mp.sqrt(3)
print('  psi1 =', [mp.nstr(x,12) for x in (-1, phi-1, -(2-phi))], ' ratios to lam-/lam+ printed above')
print('  psi2 =', [mp.nstr(x,12) for x in (-(2-r3), -(r3-1), -1)])
