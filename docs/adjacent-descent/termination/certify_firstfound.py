"""Certificates for the FIRST-FOUND rule (the user's descend_adjacent) -- TERMINATION.md §9.

Exact arithmetic (sympy) for lattice data, spectra, eigenvectors over Q(sqrt5), kernels, mod-2 orbits;
outward-rounded intervals (mpmath.iv, 100 digits) for real signs. Every decision asserted decided.

  Part A': U1 at s* (counterexample A's parameter): the start state has the Prop. 2.2 pair at positions
           (0,1); first-found examines (0,1) first => sigma at (0,1) forever (Lemma 9.1).
  Part C : U_a = [[1,3,3,3],[0,1,2,3],[0,0,1,3],[0,0,0,1]] at the RATIONAL s = 2 and s = 1/2: exact pair
           hypothesis at positions (0,1) => first-found never stops (Lemma 9.1).
  Part D : hypotheses (V) and (chain) of Theorem 9.3 (front Markov block whose alternating vector beta lies in
           V ⊇ ker B = ker(c+1), so K = 0 for every s), checked exactly by front_markov(), for
             D   U_m = [[1,2,2,-2,-3],[0,1,2,0,-3],[0,0,1,2,0],[0,0,0,1,-3],[0,0,0,0,1]],
             D'  U_c = [[1,-2,2,4,-2],[0,1,-2,0,5],[0,0,1,-4,-3],[0,0,0,1,4],[0,0,0,0,1]]  (orchestrator's kerB example),
             D'' U_6 = [[1,2,2,0,-3,3],[0,1,2,-2,-2,3],[0,0,1,-2,1,0],[0,0,0,1,2,-3],[0,0,0,0,1,1],[0,0,0,0,0,1]];
           first-found never stops at the user's algebraic s = 2^(1/(2(n+1))) and at every rational s != 1.
           Plus an interval replay of the first 40 moves at 4 values of s.
"""
import sys, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
import sympy
from mpmath import iv
import certify_counterexamples as CC
iv.dps = 100
X = sympy.Symbol('x')
decided = CC.decided

def chi_int(U, x, y):
    n = len(U); return sum(x[i] * U[i][j] * y[j] for i in range(n) for j in range(n))

def prec(G):
    n = len(G); P = [[False] * n for _ in range(n)]
    for a in reversed(range(n)):
        for b in range(a + 1, n):
            P[a][b] = G[a][b] != 0 or any(P[a][r] and P[r][b] for r in range(a + 1, b))
    return P

def interval_first_found(U, psi, start, nsteps, verbose=True):
    """Replay the user's rule with interval heights; every admissibility test and sign must be decided."""
    n = len(U); ht = lambda v: sum((psi[k] * v[k] for k in range(n) if v[k]), iv.mpf(0))
    C = [list(v) for v in start]; log = []
    for st in range(nsteps):
        G = [[chi_int(U, C[a], C[b]) for b in range(n)] for a in range(n)]
        assert all(G[a][a] == 1 for a in range(n)) and all(G[a][b] == 0 for a in range(n) for b in range(a))
        P = prec(G); found = None
        for a, b in itertools.combinations(range(n), 2):
            al = G[a][b]
            if al <= 0 or any(P[a][r] and P[r][b] for r in range(a + 1, b)): continue
            L = [r for r in range(a + 1, b) if P[r][b]]; R = [r for r in range(a + 1, b) if not P[r][b]]
            rows = [C[i] for i in list(range(a)) + L + [a, b] + R + list(range(b + 1, n))]; p = a + len(L)
            for kind, (mv, pv) in ((1, (b, a)), (2, (a, b))):
                r = [C[mv][k] - al * C[pv][k] for k in range(n)]
                hr, hm = ht(r), ht(C[mv])
                adm = abs(hr) < hm
                assert adm is not None, 'admissibility undecided'
                if adm:
                    neg = hr < 0
                    if neg is not True: decided(hr > 0, 'sign of new vector decided')
                    v = [-t for t in r] if neg is True else r
                    if mv == b: rows[p], rows[p + 1] = v, C[a]
                    else: rows[p], rows[p + 1] = C[b], v
                    found = ((a, b), 'sigma' if kind == 1 else 'sigma^-1', al, rows); break
            if found: break
        if not found: return C, log, 'stall'
        log.append(found[:3]); C = found[3]
    return C, log, 'running'

def sage_left_eigvec(c, lam):
    """exact left eigenvector, first nonzero entry 1 (Sage echelon normalization)"""
    v = (c.T - lam * sympy.eye(c.shape[0])).nullspace()
    assert len(v) == 1; v = v[0]
    first = next(t for t in v if sympy.simplify(t) != 0)
    return [sympy.radsimp(sympy.simplify(t / first)) for t in v]

def to_iv(e):
    """interval enclosure of a real algebraic expression via mpmath at 120 digits (outward padding)."""
    from mpmath import mp, mpf
    mp.dps = 130; x = sympy.N(e, 125); xm = mpf(str(x))
    pad = mpf(10) ** -110
    return iv.mpf([xm - pad, xm + pad])

def partA_ff():
    print('=== Part A\': U1 at s*, first-found rule ===')
    U = [[1, -3, 3, -1], [0, 1, 0, -4], [0, 0, 1, -4], [0, 0, 0, 1]]
    D = CC.spectral(U, 'U1'); lp, lm = D['lp'], D['lm']; n = 4
    t = (iv.mpf(3) - iv.sqrt(5)) / 2
    s2 = -(lm[0] + t * lm[1]) / (lp[0] + t * lp[1]); decided(s2 > 0, 's*^2 > 0'); s = iv.sqrt(s2)
    psi = [s * lp[k] + lm[k] / s for k in range(n)]
    eps = [1 if (x > 0) is True else (-1 if decided(x < 0, 'sign') else 0) for x in psi]
    decided(eps[0] == -1 and eps[1] == 1, 'Gamma_0 positions (0,1) hold (-e0, e1)')
    decided(-eps[0] * eps[1] * U[0][1] == 3 or eps[0] * eps[1] * U[0][1] == 3, 'G01 = 3')
    print('   psi(-e0) = mu_- psi(e1) holds exactly by the definition of s* (psi(e0) + t psi(e1) = 0, t = mu_-(3)).')
    start = [[eps[a] * int(a == b) for b in range(n)] for a in range(n)]
    C, log, st = interval_first_found(U, psi, start, 12)
    decided(all(m[0] == (0, 1) and m[1] == 'sigma' for m in log) and len(log) == 12, 'first 12 first-found moves = sigma at (0,1)')
    print('   interval replay: first 12 moves', set((m[0], m[1], m[2]) for m in log), '-> Lemma 9.1: infinite')

def partC():
    print('=== Part C: U_a, rational s = 2 and 1/2, first-found rule ===')
    U = [[1, 3, 3, 3], [0, 1, 2, 3], [0, 0, 1, 3], [0, 0, 0, 1]]; n = 4
    Um = sympy.Matrix(U); c = -Um.inv() * Um.T; A = Um + Um.T
    chp = sympy.factor(c.charpoly(X).as_expr()); print('   chi_c =', chp)
    decided(sympy.expand(chp - (X - 1) ** 2 * (X ** 2 - 7 * X + 1)) == 0, 'chi_c = (x-1)^2 (x^2-7x+1)')
    r5 = sympy.sqrt(5); rho = (7 + 3 * r5) / 2
    print('   rho = (7+3 sqrt5)/2 ~', sympy.N(rho, 12), '; other eigenvalues 1, 1, 1/rho: rho simple, strictly dominant')
    lp = sage_left_eigvec(c, rho); lmS = sage_left_eigvec(c, 1 / rho)
    print('   lambda_+ =', lp); print('   lambda_- (Sage) =', lmS)
    decided(all(sympy.simplify(lmS[k] - lp[k].subs(r5, -r5)) == 0 for k in range(n)), 'lambda_- = tau(lambda_+) (Galois conjugation)')
    w = [lp[k] + lmS[k] for k in range(n)]; xv = Um.inv().T * sympy.Matrix(w)
    cxx = sympy.nsimplify(sympy.simplify((xv.T * Um * xv)[0])); print('   sign rule: chi(x,x) =', cxx)
    eta = 1 if bool(cxx > 0) else -1; decided(bool(cxx != 0), 'sign rule decided'); lm = [eta * t for t in lmS]
    print('   eta =', eta)
    # genericity: V0 = ker (c-1)^2, A on V0
    V0 = ((c - sympy.eye(n)) ** 2).nullspace(); decided(len(V0) == 2, 'V0 2-dim')
    r = sympy.Matrix([0, -1, 1, 0]); v = sympy.Matrix([3, -5, 0, 3])
    decided(((c - sympy.eye(n)) ** 2 * r).is_zero_matrix and ((c - sympy.eye(n)) ** 2 * v).is_zero_matrix, 'r, v in V0')
    # (r, v) is a Z-basis of V0 ∩ Z^4: coordinates of V0-vectors x r + y v' with v' = v/3 are integral iff y in 3Z
    GA = [[(a.T * A * b)[0] for b in (r, v)] for a in (r, v)]; print('   A on (r, v):', GA)
    decided(GA == [[0, 0], [0, -40]], 'A|V0 = diag(0,-40): no lattice vector of V0 has norm 2 => no real root in V0')
    print('   => (Galois lemma, f = x^2-7x+1 palindromic irreducible, s rational != 1) psi_s generic')
    a = 3
    for s, mu, kindname in ((sympy.Integer(2), (a + r5) / 2, 'sigma^-1'), (sympy.Rational(1, 2), (a - r5) / 2, 'sigma')):
        psi = [s * lp[k] + lm[k] / s for k in range(n)]
        diff = sympy.radsimp(sympy.simplify(psi[0] - mu * psi[1]))
        decided(diff == 0, 'psi_s(e0) = mu psi_s(e1) EXACTLY at s = %s' % s)
        ps = [sympy.N(p, 30) for p in psi]; print('   s =', s, ': psi(e_k) =', [sympy.N(p, 12) for p in psi], ' mu =', sympy.N(mu, 12))
        decided(bool(ps[0] * ps[1] > 0), 'psi(e0), psi(e1) of the same sign (so G01 = U01 = 3 after normalization)')
        psiv = [to_iv(p) for p in psi]
        eps = [1 if (x > 0) is True else (-1 if decided(x < 0, 'sign') else 0) for x in psiv]
        start = [[eps[i] * int(i == j) for j in range(n)] for i in range(n)]
        C, log, st = interval_first_found(U, psiv, start, 10)
        decided(len(log) == 10 and all(m[0] == (0, 1) and m[1] == kindname for m in log), 'first 10 moves = %s at (0,1)' % kindname)
        print('   interval replay: first 10 moves are', kindname, 'at (0,1) -> Lemma 9.1: infinite')

def mod2_orbit(A):
    n = len(A); orb = set(); stack = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    while stack:
        v = stack.pop()
        if v in orb: continue
        orb.add(v)
        for i in range(n):
            al = sum(A[i][k] * v[k] for k in range(n)); w = list(v); w[i] = (w[i] - al) % 2; stack.append(tuple(w))
    return orb

def outside_prec(U):
    """precedence among positions >= 3, which never move during a front-block run (G_ab = +-U_ab != 0)"""
    n = len(U); P = [[False] * n for _ in range(n)]
    for a in reversed(range(3, n)):
        for b in range(a + 1, n):
            P[a][b] = U[a][b] != 0 or any(P[a][r] and P[r][b] for r in range(a + 1, b))
    return P

def front_markov(U, name, svals, nreplay=40):
    """Hypotheses of Theorem 9.3 (front Markov block with K = 0 for every s), checked exactly, plus an
    interval replay of the first nreplay first-found moves at each s in svals."""
    print('=== Part D (Theorem 9.3):', name, '=', U, '===')
    n = len(U)
    D = CC.spectral(U, name)          # rho real simple strictly dominant; f palindromic irreducible; eta
    Um = sympy.Matrix(U); c = D['c']; A = Um + Um.T; f = D['f']
    # (i) Markov block at positions 0,1,2 and its line-model signs delta
    decided(all(abs(U[i][j]) == 2 for i, j in ((0, 1), (0, 2), (1, 2))) and U[0][1] * U[0][2] * U[1][2] == 8,
            'Markov block: |U01|=|U02|=|U12|=2, product 8')
    dl = [1, 1 if U[0][1] == 2 else -1, 1 if U[0][2] == 2 else -1]
    decided(dl[1] * dl[2] * U[1][2] == 2, 'line-model signs consistent')
    beta = sympy.Matrix([dl[0], -dl[1], dl[2]] + [0] * (n - 3))
    # (ii) V = rational kernel of lambda_+ and lambda_- = ker h(c), h = chi_c / f (f palindromic) ; V = Q beta
    chp = sympy.Poly(c.charpoly(X).as_expr(), X); h = sympy.quo(chp, sympy.Poly(f, X))
    decided(sympy.rem(chp, sympy.Poly(f, X)).is_zero, 'f divides chi_c')
    hc = sympy.zeros(n)
    for co in h.all_coeffs(): hc = hc * c + co * sympy.eye(n)
    V = hc.nullspace()
    Vm = sympy.Matrix.hstack(*V).T.rref()[0]           # RREF basis b_1..b_k (rows), pivot coordinate of b_i is 1
    k = Vm.shape[0]; piv = [next(j for j in range(n) if Vm[i, j] != 0) for i in range(k)]
    print('   chi_c =', sympy.factor(chp.as_expr()), '; dim V =', k, '; RREF basis of V:', [list(Vm.row(i)) for i in range(k)])
    # V ∩ span(e0,e1,e2) = Q beta
    sub = sympy.Matrix([[Vm[i, j] for i in range(k)] for j in range(3, n)])   # coordinates 3..n-1 of sum t_i b_i
    ns = sub.nullspace()
    decided(len(ns) == 1, 'V ∩ span(e0,e1,e2) is a line')
    w = sum((ns[0][i] * Vm.row(i) for i in range(k)), sympy.zeros(1, n)).T
    decided(sympy.Matrix.hstack(w, beta).rank() == 1, 'V ∩ span(e0,e1,e2) = Q beta, beta = %s' % list(beta))
    decided((beta.T * A * beta)[0] == 2, 'A(beta,beta) = 2')
    Ai = [[int(A[i, j]) for j in range(n)] for i in range(n)]; orb = mod2_orbit(Ai)
    # all norm-2 lattice vectors of V (need A|V definite), each must fail the mod-2 root test
    G = Vm * A * Vm.T
    if all(G[:i, :i].det() > 0 for i in range(1, k + 1)):
        Gi = G.inv(); den = sympy.ilcm(*[sympy.fraction(x)[1] for x in Vm])
        box = [int(sympy.floor(sympy.sqrt(2 * Gi[i, i]))) for i in range(k)]
        norm2 = []
        for tt_ in itertools.product(*[range(-b, b + 1) for b in box]):
            tv = sympy.Matrix([tt_]); vec = tv * Vm
            if all(x.is_integer for x in vec) and (tv * G * tv.T)[0] == 2: norm2.append(tuple(int(x) for x in vec))
        print('   A|V positive definite; norm-2 lattice vectors of V:', norm2)
        decided(all(tuple(x % 2 for x in v) not in orb for v in norm2), 'no norm-2 vector of V is a real root (mod-2 test)')
    else:
        decided(all(G[i, i] <= 0 for i in range(k)) and (k == 1 or G.det() >= 0), 'A|V negative semidefinite: no norm-2 vector in V')
    bm = tuple(int(x) % 2 for x in beta)
    decided(bm not in orb, 'beta mod 2 not in the mod-2 orbit of the simple roots => beta is not a real root')
    print('   mod-2 orbit of the simple roots:', len(orb), 'classes; beta mod 2 =', bm, 'is not among them => psi generic')
    # (iii) chain condition: J = {j >= 3 : phi_j != 0, phi_j(beta) = 0}; every k >= 3 is j or preceded by some j in J
    phi = {j: [U[i][j] for i in range(3)] for j in range(3, n)}
    J = [j for j in range(3, n) if any(phi[j]) and sum(phi[j][i] * beta[i] for i in range(3)) == 0]
    P = outside_prec(U)
    ok = all(any(j == k or (j < k and P[j][k]) for j in J) for k in range(3, n))
    decided(ok, 'chain condition: every outside position k is in J = %s or preceded by one (J: phi_j != 0 kills beta)' % J)
    print('   phi_j = chi(., e_j)|block:', phi, ' J =', J)
    print('   genericity: at s = 2^(1/(2(n+1))) by Lemma 2.4(c); at rational s != 1 by Lemma 2.4(b) (f palindromic).')
    lp, lm = D['lp'], D['lm']
    for nm, s in svals:
        psi = [s * lp[k] + lm[k] / s for k in range(n)]
        eps = [1 if (x > 0) is True else (-1 if decided(x < 0, 'sign') else 0) for x in psi]
        K = sum((int(beta[i]) * psi[i] for i in range(3)), iv.mpf(0))
        start = [[eps[i] * int(i == j) for j in range(n)] for i in range(n)]
        C, log, st = interval_first_found(U, psi, start, nreplay)
        decided(len(log) == nreplay and all(m[0] in ((0, 1), (1, 2)) for m in log), 'first %d moves are block moves' % nreplay)
        print('   s =', nm, ': signs', eps, ' heights', [iv.nstr(abs(x), 6) for x in psi], ' K in', iv.nstr(K, 3),
              '| moves:', sorted(set((m[0], m[1]) for m in log)))
    print('   => Theorem 9.3: the first-found run is infinite at every s with psi_s generic and ker psi_s ∩ Lambda_B = Z beta.')

def partD():
    salg = lambda n: iv.mpf(2) ** (iv.mpf(1) / (2 * (n + 1)))
    std = lambda n: [('2^(1/%d)' % (2 * (n + 1)), salg(n)), ('28/25', CC.ivq('28/25')), ('2', iv.mpf(2)), ('1/2', CC.ivq('1/2'))]
    front_markov([[1, 2, 2, -2, -3], [0, 1, 2, 0, -3], [0, 0, 1, 2, 0], [0, 0, 0, 1, -3], [0, 0, 0, 0, 1]], 'U_m (D)', std(5))
    front_markov([[1, -2, 2, 4, -2], [0, 1, -2, 0, 5], [0, 0, 1, -4, -3], [0, 0, 0, 1, 4], [0, 0, 0, 0, 1]], "U_c (D')", std(5))
    front_markov([[1, 2, 2, 0, -3, 3], [0, 1, 2, -2, -2, 3], [0, 0, 1, -2, 1, 0], [0, 0, 0, 1, 2, -3], [0, 0, 0, 0, 1, 1],
                  [0, 0, 0, 0, 0, 1]], "U_6 (D'')", std(6))

if __name__ == '__main__':
    partA_ff(); partC(); partD()
    print('ALL FIRST-FOUND CHECKS PASSED')
