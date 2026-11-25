import sys, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent'); sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
import core, sympy
from mpmath import mp, mpf, matrix
from collections import Counter
mp.dps = 50
rng = random.Random(1); X = sympy.symbols('X'); st = Counter(); ex = []
for trial in range(4000):
    U = [[1 if i == j else (rng.randint(-4, 4) if j > i else 0) for j in range(4)] for i in range(4)]
    Um = sympy.Matrix(U); A = Um + Um.T
    import numpy as np; ev = list(np.linalg.eigvalsh(np.array(A.tolist(), dtype=float)))
    sig = (sum(1 for e in ev if e > 0), sum(1 for e in ev if e < 0))
    if sig != (2, 2): continue
    c = -Um.inv() * Um.T; f = sympy.factor_list(c.charpoly(X).as_expr())
    if len(f[1]) != 1 or f[1][0][1] != 1: continue
    roots = [complex(r) for r in sympy.Poly(c.charpoly(X).as_expr(), X).nroots()]
    rho = max(roots, key=abs)
    s = mpf(2)**(mpf(1)/10); bv, err = core.beacon_rel(U, s)
    if err: st['err'] += 1; continue
    Am = matrix([[int(A[i, j]) for j in range(4)] for i in range(4)])
    psi = matrix([bv[k] for k in range(4)])
    xx = (psi.T * mp.inverse(Am) * psi)[0]
    st[('rho>0' if rho.real > 0 else 'rho<0', 'Axx>0' if xx > 0 else 'Axx<0', 'allreal' if all(abs(r.imag) < 1e-9 for r in roots) else 'notreal')] += 1
    if len(ex) < 3 and rho.real > 0: ex.append((U, rho, float(xx)))
for k, v in sorted(st.items(), key=str): print(k, v)
for e in ex: print(e)
