"""Is the minimal polynomial of rho (spectral radius of Phi) always reciprocal?"""
import random, sympy as sp, numpy as np
nr = lambda P: [complex(r) for r in np.roots([float(t) for t in P.all_coeffs()])]
random.seed(2)
x = sp.symbols('x'); nonrec = 0; cnt = 0
for trial in range(1500):
    n = random.randint(3, 8); N = sp.zeros(n, n)
    for i in range(n):
        for j in range(i + 1, n):
            if random.random() < 0.5: N[i, j] = random.choice([1, 1, 2, 3, 4])
    adj = [[N[i, j] + N[j, i] for j in range(n)] for i in range(n)]; seen = {0}; st = [0]
    while st:
        v = st.pop()
        for y in range(n):
            if adj[v][y] and y not in seen: seen.add(y); st.append(y)
    if len(seen) < n: continue
    U = sp.eye(n) - N; Phi = -U.inv() * U.T
    cp = sp.Poly(Phi.charpoly(x).as_expr(), x)
    roots = nr(cp)
    rho = max(roots, key=abs)
    if abs(rho.imag) > 1e-9 or abs(rho) < 1 + 1e-6: continue
    cnt += 1
    for f, _ in sp.factor_list(cp)[1]:
        fp = sp.Poly(f, x)
        if any(abs(complex(r) - rho) < 1e-6 for r in nr(fp)):
            c = fp.all_coeffs(); rec = c == c[::-1] or c == [-t for t in c[::-1]]
            if not rec: nonrec += 1; print('non-reciprocal:', fp.as_expr(), N.tolist())
print('wild quivers', cnt, 'non-reciprocal minimal polynomials', nonrec)
