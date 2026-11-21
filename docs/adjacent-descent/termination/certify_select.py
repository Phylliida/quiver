"""Certificate: a non-terminating first-found run at SELECT's order for a NO quiver (TERMINATION.md §10).

Theorem 10.1 (tail block).  Suppose that at some time T of the first-found run
  (a) positions p, p+1, p+2 = n-3, n-2, n-1 (the END) hold a Markov block whose line-model alternating vector
      beta = g_L - g_M + g_R lies in ker B (so K = psi(beta) = 0 for every s), with P_L = psi(g_L) and
      P_R = psi(g_R) of opposite signs (mixed pattern), and (V): V ∩ span(block) = Q beta, no real root in V;
  (b) for every prefix position a < p, with phi_a = chi(gamma_a, .) on the block lattice and Q_b = phi_a(g_b):
      either Q_L = Q_R = 0, or Q_L, Q_R are both nonzero of the same sign;
  (c) in the precedence relation determined by the (time-independent) zero pattern of G on positions 0..n-1,
      every wiggle-adjacent pair (a, b), a < p <= b, has G_ab <= 0 for ever:  b = L needs sigma*Q_L <= 0,
      b = R needs -sigma*Q_R <= 0, b = M needs Q_L + Q_R = 0  (sigma = sgn P_L);
  (d) no pair of prefix positions has an admissible move.
Then the first-found run never stops; from T on it only moves the block (Euclidean algorithm, heights -> 0).
Proof: TERMINATION.md §10.  This script checks (a)-(d) exactly / in interval arithmetic after an interval
replay of the transient, for the kerB quiver found by sel_hunt.py at SELECT's order.
"""
import sys, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation'); sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
import sympy
from mpmath import iv
import certify_counterexamples as CC
from certify_firstfound import interval_first_found, mod2_orbit, chi_int, prec
import mutation_acyclic as M
import user_v2_sim as S
iv.dps = 100
decided = CC.decided
X = sympy.Symbol('x')

def select_order(B):
    src = open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/selected_search.py').read()
    ns = {}; exec(src.split('rank, count, seed, W')[0].split('mp.dps = 60')[1], {'M': M, **globals()}, ns)
    return ns['selected_order'](B)

def V_check(U, block):
    """exact: V = ker h(c), h = chi_c / lcm(f,f*) ; returns basis of V ∩ span(block) and the norm-2 test result"""
    n = len(U); Um = sympy.Matrix(U); c = -Um.inv() * Um.T; A = Um + Um.T
    D = CC.spectral(U, '   U')
    chp = sympy.Poly(c.charpoly(X).as_expr(), X); f = sympy.Poly(D['f'], X)
    decided(sympy.rem(chp, f).is_zero, 'f | chi_c')
    h = sympy.quo(chp, f)                       # f palindromic (checked by spectral) => lcm(f, f*) = f
    hc = sympy.zeros(n)
    for co in h.all_coeffs(): hc = hc * c + co * sympy.eye(n)
    V = hc.nullspace(); Vm = sympy.Matrix.hstack(*V).T.rref()[0]; k = Vm.shape[0]
    out = [j for j in range(n) if j not in block]
    sub = sympy.Matrix([[Vm[i, j] for i in range(k)] for j in out]); ns = sub.nullspace()
    decided(len(ns) == 1, 'V ∩ span(block) is a line')
    w = sum((ns[0][i] * Vm.row(i) for i in range(k)), sympy.zeros(1, n)).T
    G = Vm * A * Vm.T; orb = mod2_orbit([[int(A[i, j]) for j in range(n)] for i in range(n)])
    decided(all(G[:i, :i].det() > 0 for i in range(1, k + 1)), 'A|V positive definite (norm-2 enumeration possible)')
    Gi = G.inv(); box = [int(sympy.floor(sympy.sqrt(2 * Gi[i, i]))) for i in range(k)]; norm2 = []
    for tt_ in itertools.product(*[range(-b, b + 1) for b in box]):
        tv = sympy.Matrix([tt_]); vec = tv * Vm
        if all(x.is_integer for x in vec) and (tv * G * tv.T)[0] == 2: norm2.append(tuple(int(x) for x in vec))
    decided(all(tuple(x % 2 for x in v) not in orb for v in norm2), 'no norm-2 vector of V is a real root (mod 2)')
    print('   chi_c =', sympy.factor(chp.as_expr()), '| dim V =', k, '| V ∩ span(block) = Q', list(w.T),
          '| norm-2 vectors of V:', norm2, '(none in the mod-2 root orbit of size %d)' % len(orb))
    return D, w

def tail_block(B, s_name, s_iv, Tmax=400):
    n = len(B); order, why = select_order(B)
    decided(order is not None, 'SELECT passes')
    print('=== tail block certificate: B =', B, '\n   SELECT order', list(order), '| s =', s_name)
    print('   decide():', M.decide(B, verify=False).answer, '| BBH triangle (NO by subquiver):', M.subquiver_filter(B))
    U = S.companion(B, list(order)); Um = sympy.Matrix(U); Bu = Um.T - Um
    print('   U =', U)
    p = n - 3; block = [p, p + 1, p + 2]
    D, wV = V_check(U, block)
    lp, lm = D['lp'], D['lm']; psi = [s_iv * lp[k] + lm[k] / s_iv for k in range(n)]
    eps = [1 if (x > 0) is True else (-1 if decided(x < 0, 'sign psi(e_k)') else 0) for x in psi]
    C = [[eps[i] * int(i == j) for j in range(n)] for i in range(n)]
    ht = lambda v: sum((psi[k] * v[k] for k in range(n) if v[k]), iv.mpf(0))
    for T in range(Tmax + 1):
        G = [[chi_int(U, C[a], C[b]) for b in range(n)] for a in range(n)]
        ok, info = conditions(U, Bu, C, G, ht, p, wV)
        if ok:
            print('   conditions (a)-(d) hold at T =', T, ':', info); break
        C2, log, st = interval_first_found(U, psi, C, 1)
        decided(len(log) == 1 and log[0][0][0] >= p, 'transient step %d is a block move' % T)
        C = C2
    else:
        raise AssertionError('conditions not reached within Tmax')
    C2, log, st = interval_first_found(U, psi, C, 60)
    decided(len(log) == 60 and all(m[0][0] >= p for m in log), 'next 60 moves (replay) are block moves')
    print('   => Theorem 10.1: the first-found run at SELECT\'s order never stops.')

def conditions(U, Bu, C, G, ht, p, wV):
    n = len(U); L, Mi, R = p, p + 1, p + 2
    if not all(abs(G[a][b]) == 2 for a, b in ((L, Mi), (L, R), (Mi, R))): return False, 'not Markov'
    h = [ht(v) for v in C]
    # line-model vectors g_b = d_b * gamma_b with chi(g_L,g_M) = chi(g_L,g_R) = chi(g_M,g_R) = 2
    d = [1, 1 if G[L][Mi] == 2 else -1, 1 if G[L][R] == 2 else -1]
    if d[1] * d[2] * G[Mi][R] != 2: return False, 'not Markov (product)'
    g = [[d[i] * x for x in C[p + i]] for i in range(3)]
    beta = [g[0][k] - g[1][k] + g[2][k] for k in range(n)]
    if not (Bu * sympy.Matrix(beta)).is_zero_matrix: return False, 'beta not in ker B'
    if sympy.Matrix.hstack(sympy.Matrix(beta), wV).rank() != 1: return False, 'beta not the V-line'
    PL, PR = d[0] * h[L], d[2] * h[R]                                    # signed line-model points (h > 0)
    sigma = 1 if d[0] == 1 else -1                                       # sgn P_L = d_L since h_L > 0
    if not (d[0] * d[2] == -1): return False, 'pattern not mixed'
    # (b), (c): prefix functionals
    Q = {}
    for a in range(p):
        QL, QM, QR = (chi_int(U, C[a], g[i]) for i in range(3))
        if QL - QM + QR != 0: return False, 'phi(beta) != 0 ?'
        if not ((QL == 0 and QR == 0) or (QL * QR > 0)): return False, 'Q not same-signed at a=%d' % a
        Q[a] = (QL, QR)
    # zero pattern (time-independent): prefix-prefix and block-block from G; prefix-block from Q
    Z = [[G[a][b] != 0 for b in range(n)] for a in range(n)]
    for a in range(p):
        QL, QR = Q[a]; Z[a][L] = QL != 0; Z[a][R] = QR != 0; Z[a][Mi] = (QL + QR) != 0
    P = [[False] * n for _ in range(n)]
    for a in reversed(range(n)):
        for b in range(a + 1, n):
            P[a][b] = Z[a][b] or any(P[a][r] and P[r][b] for r in range(a + 1, b))
    for a in range(p):
        QL, QR = Q[a]
        for b in (L, Mi, R):
            wadj = not any(P[a][r] and P[r][b] for r in range(a + 1, b))
            if not wadj: continue
            if b == L and sigma * QL > 0: return False, '(%d,L) wiggle-adjacent with G > 0' % a
            if b == R and -sigma * QR > 0: return False, '(%d,R) wiggle-adjacent with G > 0' % a
            if b == Mi and QL + QR != 0: return False, '(%d,M) wiggle-adjacent with alternating G' % a
    # (d) prefix pairs: no admissible move (fixed data)
    for a, b in itertools.combinations(range(p), 2):
        al = G[a][b]
        if al <= 0 or any(P[a][r] and P[r][b] for r in range(a + 1, b)): continue
        for mv, pv in ((b, a), (a, b)):
            r_ = [C[mv][k] - al * C[pv][k] for k in range(n)]
            adm = abs(ht(r_)) < h[mv]
            assert adm is not None, 'undecided prefix admissibility'
            if adm: return False, 'prefix pair (%d,%d) admissible' % (a, b)
    return True, 'sigma=%d, Q (per prefix a: (Q_L, Q_R)) = %s' % (sigma, Q)

if __name__ == '__main__':
    B1 = [[0, 2, 1, -1, -1, 0], [-2, 0, 0, 0, -2, 0], [-1, 0, 0, -2, 0, 2], [1, 0, 2, 0, 2, -2], [1, 2, 0, -2, 0, 2], [0, 0, -2, 2, -2, 0]]
    tail_block(B1, '2^(1/14)', iv.mpf(2) ** (iv.mpf(1) / 14))
    tail_block(B1, '28/25', CC.ivq('28/25'))
    print('ALL SELECT CHECKS PASSED')
