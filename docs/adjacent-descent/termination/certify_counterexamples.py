"""Rigorous certificates for the two counterexamples in docs/adjacent-descent/TERMINATION.md.

Exact arithmetic (sympy) for all lattice data, characteristic polynomials, factorizations, adjugates and
nullspaces; outward-rounded interval arithmetic (mpmath.iv, 100 digits) for every real-number sign or
comparison. Every decision is asserted to be decided by the intervals (no ambiguity).

  Part A: U1 (rank 4), beacon at the algebraic parameter s* -- the GREEDY adjacent descent never stops.
  Part B: U2 (rank 5), beacon at s in {28/25, 137/100, 161/100} (Sage normalization, as in the user's
          code) -- an admissible (non-greedy) infinite run exists (rank-1 triple / subtractive Euclid).
"""
import sympy
from mpmath import iv

iv.dps = 100
X = sympy.Symbol('x')

def decided(b, what):
    assert b is True, 'undecided or false: ' + what
    return True

def ivq(q):
    q = sympy.Rational(q); return iv.mpf(int(q.p)) / int(q.q)

def ev_poly(p, r):
    """Evaluate a sympy expression polynomial in X with rational coefficients at an interval r (Horner)."""
    co = sympy.Poly(p, X).all_coeffs(); acc = iv.mpf(0)
    for a in co: acc = acc * r + ivq(a)
    return acc

def spectral(U, label):
    n = len(U); Um = sympy.Matrix(U); c = -Um.inv() * Um.T
    chp = sympy.Poly(c.charpoly(X).as_expr(), X)
    facs = sympy.factor_list(chp.as_expr())[1]
    print(label, 'charpoly =', sympy.factor(chp.as_expr()))
    ivs = chp.intervals()                     # exact isolating intervals of the real roots
    nreal = sum(m for _, m in ivs)
    decided(nreal == n, 'all roots of the characteristic polynomial are real')
    (a, b), m = max(ivs, key=lambda t: t[0][1])
    decided(m == 1, 'rho simple')
    others = [t for t in ivs if t[0] != (a, b)]
    decided(all(max(abs(lo), abs(hi)) < a for (lo, hi), _ in others), 'rho strictly dominant')
    f = [fa for fa, _ in facs if fa.subs(X, (a + b) / 2) != 0 and sympy.Poly(fa, X).count_roots(a, b) == 1][0]
    d = sympy.degree(f, X)
    decided(sympy.expand(X ** d * f.subs(X, 1 / X) - f) == 0, 'factor f of rho is palindromic (tau: rho -> 1/rho)')
    decided(len(sympy.factor_list(f)[1]) == 1, 'f irreducible over Q')
    lo, hi = sympy.Poly(f, X).refine_root(a, b, eps=sympy.Rational(1, 10 ** 95))
    rho = iv.mpf([ivq(lo).a, ivq(hi).b])
    print('   rho in', iv.nstr(rho, 25), ' f =', f)
    # left eigenvectors: rows of adj(c - xI) (row . (c - xI) = det(c - xI) e_r)
    adj = (c - X * sympy.eye(n)).adjugate()
    row = None
    for r in range(n):
        p = [sympy.expand(adj[r, k]) for k in range(n)]
        if (ev_poly(p[0], rho) != 0) is True and (ev_poly(p[0], 1 / rho) != 0) is True: row = p; break
    assert row is not None
    lp = [ev_poly(q, rho) for q in row]; lm = [ev_poly(q, 1 / rho) for q in row]
    lp = [t / lp[0] for t in lp]; lm = [t / lm[0] for t in lm]           # Sage: first entry 1
    UiT = Um.inv().T
    w = [lp[k] + lm[k] for k in range(n)]
    xv = [sum((ivq(UiT[i, j]) * w[j] for j in range(n)), iv.mpf(0)) for i in range(n)]
    cxx = sum((xv[i] * ivq(Um[i, j]) * xv[j] for i in range(n) for j in range(n)), iv.mpf(0))
    if (cxx > 0) is True: eta = 1
    else: decided(cxx < 0, 'sign rule decided'); eta = -1; lm = [-t for t in lm]
    print('   sign rule: chi_U(x,x) for lambda_- unflipped has sign', '+' if eta == 1 else '-', '-> eta =', eta)
    return dict(n=n, Um=Um, c=c, f=f, facs=facs, rho=rho, lp=lp, lm=lm, eta=eta)

def chi(Um, x, y): return sum(x[i] * Um[i, j] * y[j] for i in range(len(x)) for j in range(len(x)))

def prec(G):
    n = len(G); R = [[False] * n for _ in range(n)]
    for a in range(n - 1, -1, -1):
        for b in range(a + 1, n):
            R[a][b] = G[a][b] != 0 or any(G[a][r] != 0 and R[r][b] for r in range(a + 1, b))
    return R

def interval_greedy(Um, psi, start, nsteps):
    n = len(start); ht = lambda v: sum((psi[k] * v[k] for k in range(n) if v[k]), iv.mpf(0))
    S = [list(v) for v in start]
    for st in range(nsteps):
        G = [[int(chi(Um, S[a], S[b])) for b in range(n)] for a in range(n)]
        assert all(G[a][a] == 1 for a in range(n)) and all(G[a][b] == 0 for a in range(n) for b in range(a))
        R = prec(G); h = [ht(v) for v in S]
        for x in h: decided(x > 0, 'heights positive')
        cand = []
        for a in range(n):
            for b in range(a + 1, n):
                al = G[a][b]
                if al <= 0 or any(R[a][r] and R[r][b] for r in range(a + 1, b)): continue
                for kind in (1, 2):
                    old, new = (h[b], abs(h[b] - al * h[a])) if kind == 1 else (h[a], abs(h[a] - al * h[b]))
                    lt = new < old
                    assert lt is not None, 'admissibility undecided'
                    if lt: cand.append((old - new, a, b, kind, al))
        assert cand, 'no admissible move'
        best = max(cand, key=lambda t: t[0].a)
        for o in cand:
            if o is not best: decided(best[0] > o[0], 'greedy choice unique')
        _, a, b, kind, al = best
        mid = list(range(a + 1, b)); L = [r for r in mid if R[r][b]]; Mi = [r for r in mid if not R[r][b]]
        order = list(range(a)) + L + [a, b] + Mi + list(range(b + 1, n))
        S = [S[i] for i in order]; p = a + len(L); x, y = S[p], S[p + 1]
        v = [y[k] - al * x[k] for k in range(n)] if kind == 1 else [x[k] - al * y[k] for k in range(n)]
        hv = ht(v)
        if (hv < 0) is True: v = [-t for t in v]
        else: decided(hv > 0, 'sign of new vector decided')
        if kind == 1: S[p], S[p + 1] = v, x
        else: S[p], S[p + 1] = y, v
        print('   step', st, ': move', ('sigma' if kind == 1 else 'sigma^-1'), 'at positions', (a, b), 'alpha', al,
              '| decrease', iv.nstr(best[0], 8), '| other admissible decreases', [iv.nstr(o[0], 6) for o in cand if o is not best])
    return S

def partA():
    print('=== Part A: U1, greedy adjacent descent at s* never stops ===')
    U = [[1, -3, 3, -1], [0, 1, 0, -4], [0, 0, 1, -4], [0, 0, 0, 1]]
    D = spectral(U, 'U1'); n = 4; lp, lm = D['lp'], D['lm']; Um = D['Um']
    decided(len(sympy.factor_list(D['f'], extension=sympy.sqrt(5))[1]) == 1, 'f irreducible over Q(sqrt5)')
    t = (iv.mpf(3) - iv.sqrt(5)) / 2          # root of t^2 + U01 t + 1 = 0, U01 = -3
    s2 = -(lm[0] + t * lm[1]) / (lp[0] + t * lp[1])
    decided(s2 > 0, 's*^2 > 0'); s = iv.sqrt(s2)
    print('   s* in', iv.nstr(s, 30))
    Dd = lm[0] * lp[1] - lm[1] * lp[0]
    decided(Dd != 0, 'lambda-_0 lambda+_1 != lambda-_1 lambda+_0  (=> s*^2 not in Q(rho) => generic)')
    psi = [s * lp[k] + lm[k] / s for k in range(n)]
    print('   psi(e_k) in', [iv.nstr(x, 12) for x in psi])
    eps = []
    for x in psi:
        if (x > 0) is True: eps.append(1)
        else: decided(x < 0, 'sign of psi(e_k)'); eps.append(-1)
    start = [[eps[a] * int(a == b) for b in range(n)] for a in range(n)]
    S = interval_greedy(Um, psi, start, 2)
    G = [[int(chi(Um, S[a], S[b])) for b in range(n)] for a in range(n)]
    print('   state after 2 steps:', S); print('   Gram:', G)
    decided(S[0] == start[0] and S[1] == start[1], 'positions 0,1 still hold eps0 e0, eps1 e1')
    decided(eps[0] == -eps[1] and G[0][1] == 3, 'pair: G01 = 3, psi(e0) = -t psi(e1) with t = mu_- = (3-sqrt5)/2')
    decided(G[2][3] < 0, 'G23 < 0')
    g2 = (G[1][2], G[0][2]); g3 = (G[1][3], G[0][3])
    decided(g2[1] < g2[0] < 0, 'g2: g_1 < g_0 < 0'); decided(g3[1] > g3[0] > 0, 'g3: g_1 > g_0 > 0')
    print('   tail data: (g2_0,g2_1) =', g2, ' (g3_0,g3_1) =', g3, ' G23 =', G[2][3])
    print('   => by the Tail Lemma of TERMINATION.md every later state has exactly one admissible move;'
          ' the greedy run is infinite.')

def partB(s):
    print('=== Part B: U2, s =', s, ' an infinite admissible run (rank-1 triple) ===')
    U = [[1, -2, 2, 0, 3], [0, 1, -2, -2, -2], [0, 0, 1, 3, 1], [0, 0, 0, 1, -1], [0, 0, 0, 0, 1]]
    D = spectral(U, 'U2'); n = 5; lp, lm = D['lp'], D['lm']; Um = D['Um']; c = D['c']
    sq = ivq(s); psi = [sq * lp[k] + lm[k] / sq for k in range(n)]
    print('   psi(e_k) in', [iv.nstr(x, 12) for x in psi])
    eps = []
    for x in psi[:3]:
        if (x > 0) is True: eps.append(1)
        else: decided(x < 0, 'sign of psi(e_k)'); eps.append(-1)
    for j, k in ((0, 1), (0, 2), (1, 2)): decided(eps[j] * eps[k] * U[j][k] == 2, 'normalized block Gram entry = +2')
    h = [abs(x) for x in psi[:3]]
    decided(h[1] > h[0], 'h1 > h0'); decided(h[1] > h[2], 'h1 > h2'); decided(h[0] + h[2] > h[1], 'K = h0 - h1 + h2 > 0')
    print('   heights h0,h1,h2 =', [iv.nstr(x, 10) for x in h], ' K =', iv.nstr(h[0] - h[1] + h[2], 10))
    # genericity: V0 = ker g(c) for the other factors g; no real root there
    others = [fa for fa, _ in D['facs'] if sympy.expand(fa - D['f']) != 0]
    gc = sympy.eye(n)
    for fa in others:
        P = sympy.Poly(fa, X).all_coeffs(); M = sympy.zeros(n)
        for co in P: M = M * c + co * sympy.eye(n)
        gc = gc * M
    V0 = gc.nullspace()
    print('   V0 = ker g(c), g =', others, ' basis', [list(v) for v in V0])
    decided(len(V0) == 1, 'V0 is a line')
    v0 = V0[0] * sympy.lcm([sympy.fraction(q)[1] for q in V0[0]]); v0 = v0 / sympy.gcd(list(v0))
    A = Um + Um.T; Av = (v0.T * A * v0)[0]
    decided(Av != 2, 'A(v0,v0) != 2 (so no real root lies in V0)')
    print('   v0 =', list(v0), ' A(v0,v0) =', Av, '  => psi_s generic (Galois lemma, s rational != 1)')
    g = [[eps[j] * int(j == k) for k in range(n)] for j in range(3)]
    P = sympy.Matrix([[g[0][k] - g[1][k] for k in range(n)], [g[2][k] - g[1][k] for k in range(n)], list(v0)])
    decided(P.rank() == 3, 'V0 meets span(g0-g1, g2-g1) only in 0  (=> gap ratio irrational)')
    print('   => by the Triple Lemma of TERMINATION.md there is an infinite admissible run (always move the')
    print('      block pair with the smaller gap); heights converge to K > 0.')

if __name__ == '__main__':
    partA()
    for s in ('28/25', '137/100', '161/100'): partB(s)
    print('ALL CHECKS PASSED')
