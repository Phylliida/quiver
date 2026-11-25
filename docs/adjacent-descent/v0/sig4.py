import random, sympy
from collections import Counter
rng = random.Random(2); X = sympy.symbols('X'); st = Counter()
def sig(M):
    co = [c for c in sympy.Poly(M.charpoly(X).as_expr(), X).all_coeffs() if c != 0]
    pos = sum(1 for a, b in zip(co, co[1:]) if a*b < 0); z = M.shape[0] - len(co) + 1
    return (pos, M.shape[0] - pos - z)
for trial in range(3000):
    U = [[1 if i == j else (rng.randint(-4, 4) if j > i else 0) for j in range(4)] for i in range(4)]
    Um = sympy.Matrix(U); s4 = sig(Um + Um.T)
    c = -Um.inv() * Um.T; p = c.charpoly(X).as_expr(); f = sympy.factor_list(p)
    if len(f[1]) != 1 or f[1][0][1] != 1: continue
    r = [complex(x) for x in sympy.Poly(p, X).nroots()]; rho = max(r, key=abs)
    if abs(rho) < 1 + 1e-9: st[(s4, 'no |rho|>1')] += 1; continue
    st[(s4, 'rho>0' if rho.real > 0 else 'rho<0')] += 1
for k, v in sorted(st.items(), key=str): print(k, v)
