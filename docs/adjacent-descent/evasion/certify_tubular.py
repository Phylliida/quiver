"""Certificate: the user's first-found adjacent descent never stops on U8 (and the rank-1-triple detector
and rule R1 never fire), mechanism = TUBULAR K=0 BLOCK.  See EVASION.md (Theorem T).

Exact arithmetic (sympy / Python integers / Fractions) for all lattice data; outward-rounded interval
arithmetic (mpmath.iv) for every real sign (via certify_counterexamples.spectral).  Every decision is
asserted decided.
  Part 1  block hypotheses of Theorem T (exact)
  Part 2  planting: P in ker B; spectrum; V cap span(block) = P; outside heights nonzero (exact)
  Part 3  BFS over block configurations (exact): no rank-1 triple inside the block, ever, any slope
  Part 4  interval replay at s = 2^(1/18) and s = 28/25 until every block height < m (m from the finite
          sets F_j): every move is a block move, no rank-1 triple, R1 decided false at every state
  Part 5  exact exclusion of R1 for all later states (block-outside pairs: K-linear ratio line;
          outside-outside pair fixed)
usage: certify_tubular.py [U-file]"""
import sys, itertools
from fractions import Fraction
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent')
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import sympy
from mpmath import iv
import certify_counterexamples as CC
import bfs_block
iv.dps = 120
X = sympy.Symbol('x')
decided = CC.decided

U = eval(open(sys.argv[1]).read()) if len(sys.argv) > 1 else \
    [[1,-2,-1,-1,-1,-1,-1,1],[0,1,1,1,1,1,1,-3],[0,0,1,0,0,0,0,-1],[0,0,0,1,0,0,0,-1],
     [0,0,0,0,1,0,0,-1],[0,0,0,0,0,1,0,-1],[0,0,0,0,0,0,1,3],[0,0,0,0,0,0,0,1]]
k = int(sys.argv[2]) if len(sys.argv) > 2 else 6
n = len(U)
print('U =', U, ' block = positions 0..%d' % (k - 1))
Um = sympy.Matrix(U)
decided(all(U[i][i] == 1 for i in range(n)) and all(U[i][j] == 0 for i in range(n) for j in range(i)), 'U upper unitriangular')

def chi(x, y): return sum(x[i] * U[i][j] * y[j] for i in range(n) for j in range(n) if x[i] and y[j])

# ---------------------------------------------------------------- integer helpers
def int_kernel(N, m):
    """Z-basis of {v in Z^m : N v = 0} (N list of integer rows), by unimodular column reduction."""
    rows = [list(r) for r in N]; T = [[int(i == j) for j in range(m)] for i in range(m)]
    col = 0
    for r in range(len(rows)):
        if col >= m: break
        while True:
            nz = [j for j in range(col, m) if rows[r][j] != 0]
            if not nz: break
            p = min(nz, key=lambda j: abs(rows[r][j]))
            for M_ in (rows, T):
                for row in M_: row[col], row[p] = row[p], row[col]
            done = True
            for j in range(col + 1, m):
                if rows[r][j] != 0:
                    q = rows[r][j] // rows[r][col]
                    for M_ in (rows, T):
                        for row in M_: row[j] -= q * row[col]
                    if rows[r][j] != 0: done = False
            if done: col += 1; break
    return [[T[i][j] for i in range(m)] for j in range(col, m)]

def fincke_pohst(Q, bound):
    """all nonzero integer x with x^T Q x <= bound (Q positive definite rational), exact."""
    m = len(Q); Qf = [[Fraction(Q[i][j]) for j in range(m)] for i in range(m)]
    # LDL^T
    Lm = [[Fraction(0)] * m for _ in range(m)]; Dg = [Fraction(0)] * m
    for i in range(m):
        Dg[i] = Qf[i][i] - sum(Lm[i][t] ** 2 * Dg[t] for t in range(i))
        decided(Dg[i] > 0, 'Fincke-Pohst: Q positive definite')
        Lm[i][i] = Fraction(1)
        for j in range(i + 1, m):
            Lm[j][i] = (Qf[j][i] - sum(Lm[j][t] * Lm[i][t] * Dg[t] for t in range(i))) / Dg[i]
    # x^T Q x = sum_i D_i (x_i + sum_{j>i} L_ji x_j)^2
    out = []
    x = [0] * m
    def rec(i, rem):
        if i < 0:
            if any(x): out.append(list(x))
            return
        c = sum(Lm[j][i] * x[j] for j in range(i + 1, m))
        # D_i (x_i + c)^2 <= rem
        import math
        r2 = rem / Dg[i]
        lo = math.floor(-c - math.isqrt(int(r2) + 1) - 2); hi = math.ceil(-c + math.isqrt(int(r2) + 1) + 2)
        for xi in range(lo, hi + 1):
            t = Dg[i] * (xi + c) ** 2
            if t <= rem:
                x[i] = xi; rec(i - 1, rem - t)
        x[i] = 0
    rec(m - 1, Fraction(bound))
    return out

# ================================================================ Part 1
print('=== Part 1: block hypotheses (exact) ===')
G = [row[:k] for row in U[:k]]; Gm = sympy.Matrix(G); AG = Gm + Gm.T
cG = -Gm.inv() * Gm.T
decided(cG * cG == sympy.eye(k), 'c_G^2 = I (Coxeter transformation of the block is an involution)')
chA = sympy.Poly(AG.charpoly(X).as_expr(), X)
cA = chA.all_coeffs(); dA = len(cA) - 1
# real symmetric matrix: all eigenvalues >= 0 iff the coefficients of det(xI - A) alternate in sign
decided(all((-1) ** i * cA[i] >= 0 for i in range(dA + 1)), 'A_G positive semidefinite (alternating charpoly)')
mult0 = 0
while cA[dA - mult0] == 0: mult0 += 1
decided(mult0 == 2 and AG.rank() == k - 2, 'corank(A_G) = 2')
Rad = []
for v in AG.nullspace():
    l = sympy.lcm([t.q for t in v]); Rad.append([int(t * l) for t in v])
Rlat = int_kernel([[int(AG[i, j]) for j in range(k)] for i in range(k)], k)   # Z-basis of R
decided(len(Rlat) == 2, 'integral basis of R')
d1, d2 = Rlat
Pcols = (sympy.eye(k) - cG).columnspace()
decided(len(Pcols) == k - 2, 'rank P = k - 2')
decided(sympy.Matrix.hstack(*(Pcols + [sympy.Matrix(d1), sympy.Matrix(d2)])).rank() == k, 'P cap R = 0')
BG = Gm.T - Gm
decided(all((BG * p).is_zero_matrix for p in Pcols), 'P = ker(G^T - G) = ker(c_G + 1)')
chiG = lambda x, y: sum(x[i] * G[i][j] * y[j] for i in range(k) for j in range(k))
om12 = chiG(d1, d2)
decided(om12 != 0, 'omega12 = chi(d1, d2) = %d != 0 (chi skew nondegenerate on R)' % om12)
# lattice P cap Z^k and its norm-2 vectors
Pperp = sympy.Matrix.hstack(*Pcols).T.nullspace()          # y with p . y = 0 for all p in P
Nint = []
for y in Pperp:
    l = sympy.lcm([t.q for t in y]); Nint.append([int(t * l) for t in y])
PL = int_kernel(Nint, k)
decided(len(PL) == k - 2 and all(sympy.Matrix(PL).T.rank() == k - 2 for _ in [0]), 'Z-basis of P cap Z^k')
decided(all(sympy.Matrix.hstack(*Pcols, sympy.Matrix(v)).rank() == k - 2 for v in PL), 'basis vectors lie in P')
QP = [[sum(PL[a][i] * int(AG[i, j]) * PL[b][j] for i in range(k) for j in range(k)) for b in range(k - 2)] for a in range(k - 2)]
sols = fincke_pohst(QP, 2)
decided(len(sols) == 0, 'P contains no vector of A-norm <= 2 (Fincke-Pohst, Gram %s)' % QP)
print('   R basis', d1, d2, ' P cap Z^k basis', PL)

# ================================================================ Part 2
print('=== Part 2: planting, spectrum, V ===')
B = Um.T - Um
for p in Pcols:
    pp = sympy.Matrix(list(p) + [0] * (n - k))
    decided((B * pp).is_zero_matrix, 'P subset ker B (outside columns orthogonal to P)')
attached = [j for j in range(k, n) if any(U[i][j] for i in range(k))]
print('   attached outside vertices:', attached)
decided(len(attached) >= 1, 'some outside vertex attached')
D = CC.spectral(U, '   U')
c = D['c']; f = D['f']; chp = sympy.Poly(c.charpoly(X).as_expr(), X)
h = sympy.quo(chp.as_expr(), f)                 # f palindromic (spectral) => lcm(f, f*) = f
hc = sympy.zeros(n)
for co in sympy.Poly(h, X).all_coeffs(): hc = hc * c + co * sympy.eye(n)
Vb = hc.nullspace()
dimV = len(Vb)
VM = sympy.Matrix.hstack(*Vb) if Vb else sympy.zeros(n, 0)
# V cap span(e_0..e_{k-1}): vectors of V with zero outside coordinates
outside = VM[k:, :]
dim_cap = dimV - outside.rank()
Pfull = [sympy.Matrix(list(p) + [0] * (n - k)) for p in Pcols]
decided(all(sympy.Matrix.hstack(VM, q).rank() == dimV for q in Pfull), 'P subset V')
decided(dim_cap == k - 2, 'V cap span(block) = P  (dim V = %d)' % dimV)
for j in range(k, n):
    ej = sympy.Matrix([int(i == j) for i in range(n)])
    decided(sympy.Matrix.hstack(VM, ej).rank() == dimV + 1, 'e_%d not in V (outside height nonzero)' % j)
print('   => at s = 2^(1/(2(n+1))) (Lemma 2.4(c)) and every rational s != 1 (Lemma 2.4(b)): the rational kernel')
print('      of psi_s on span(block) is exactly P, i.e. the slope is irrational; psi_s kills P for every s.')

# ================================================================ Part 3
print('=== Part 3: BFS over block configurations ===')
vals = [G[i][j] for i in range(k) for j in range(i + 1, k)]
res = bfs_block.run_bfs(vals, 500000)
print('   ', res[0], 'nodes', res[1], 'configs', res[2], 'edges', res[4], 'problems', len(res[3]))
decided(res[0] == 'DONE' and len(res[3]) == 0, 'block BFS closed: no stall, no rank-1 triple, no zero vector in any reachable configuration')

# ================================================================ Part 4 / 5 helpers
lp, lm = D['lp'], D['lm']
def psi_iv(s): return [s * lp[t] + lm[t] / s for t in range(n)]
r = lambda v: (chiG(d1, v[:k]), chiG(d2, v[:k]))
E = [[int(i == j) for j in range(n)] for i in range(n)]
rb = [r(E[i]) for i in range(k)]
a0, b0 = next((a, b) for a, b in itertools.combinations(range(k), 2) if rb[a][0] * rb[b][1] - rb[a][1] * rb[b][0] != 0)
det0 = rb[a0][0] * rb[b0][1] - rb[a0][1] * rb[b0][0]
def solve2(ya, yb):   # covector z with z . r(e_a0) = ya, z . r(e_b0) = yb
    return ((ya * rb[b0][1] - yb * rb[a0][1]) / det0, (rb[a0][0] * yb - rb[b0][0] * ya) / det0)
cj = {}
for j in attached:
    z = solve2(Fraction(U[a0][j]), Fraction(U[b0][j]))
    decided(all(z[0] * rb[i][0] + z[1] * rb[i][1] == U[i][j] for i in range(k)), 'phi_%d = c_%d . r on the block' % (j, j))
    cj[j] = z
# r(M) lattice basis (2 x k integer matrix -> HNF via int_kernel on its transpose's complement): use gcd reduction
def lattice2(vecs):
    basis = []
    vs = [list(v) for v in vecs if v != (0, 0)]
    # 2D lattice reduction by repeated gcd on first coordinate
    a = [0, 0]; b = [0, 0]
    import math
    g = 0
    for v in vs: pass
    M_ = sympy.Matrix(vs).T   # 2 x m
    from sympy.matrices.normalforms import hermite_normal_form
    H = hermite_normal_form(M_)
    cols = [tuple(int(t) for t in H[:, i]) for i in range(H.shape[1]) if any(H[:, i])]
    return cols
rM = lattice2(rb)
decided(len(rM) == 2, 'r(M) has rank 2')

def replay(s, sname, Nmax=3000):
    print('--- replay at s =', sname)
    psi = psi_iv(s)
    ht = lambda v: sum((psi[t] * v[t] for t in range(n) if v[t]), iv.mpf(0))
    # psih: psi(v) = psih . r(v) on the block
    psih = solve2(ht(E[a0]), ht(E[b0]))
    for i in range(k):
        decided(abs(psih[0] * rb[i][0] + psih[1] * rb[i][1] - ht(E[i])) < iv.mpf(10) ** (-80), 'psi = psih . r on e_%d' % i)
    C = [list(v) for v in E]
    for i in range(n):
        hv = ht(C[i]); neg = hv < 0
        if neg is not True: decided(hv > 0, 'initial sign decided')
        else: C[i] = [-t for t in C[i]]
    H = max((ht(C[i]) for i in range(k)), key=lambda z: z.b).b
    # finite sets F_j and m
    m = None
    for j in attached:
        b1, b2 = rM
        L1 = (psih[0] * b1[0] + psih[1] * b1[1], psih[0] * b2[0] + psih[1] * b2[1])
        L2q = (cj[j][0] * b1[0] + cj[j][1] * b1[1], cj[j][0] * b2[0] + cj[j][1] * b2[1])
        L2 = tuple(iv.mpf(t.numerator) / t.denominator for t in L2q)
        dt = L1[0] * L2[1] - L1[1] * L2[0]
        decided((dt != 0) is True, 'psih and c_%d independent' % j)
        # (u,v) = M^-1 (y1, y2), y1 in (0, H], y2 in [-2, 2]
        y1 = iv.mpf([0, H]); y2 = iv.mpf([-2, 2])
        u = (L2[1] * y1 - L1[1] * y2) / dt; v = (-L2[0] * y1 + L1[0] * y2) / dt
        import math
        F = []
        for uu in range(int(math.floor(u.a)) - 1, int(math.ceil(u.b)) + 2):
            for vv in range(int(math.floor(v.a)) - 1, int(math.ceil(v.b)) + 2):
                if (uu, vv) == (0, 0): continue
                hval = L1[0] * uu + L1[1] * vv; cval = L2[0] * uu + L2[1] * vv
                if (hval <= 0) is True or (hval > H) is True or (abs(cval) > 2) is True: continue
                F.append((uu, vv, hval))
        mj = min((t[2].a for t in F), default=None)
        print('   F_%d has %d points; min height %s' % (j, len(F), iv.nstr(iv.mpf(mj), 8) if mj is not None else '-'))
        if mj is not None: m = mj if m is None else min(m, mj)
    print('   m =', iv.nstr(iv.mpf(m), 10) if m is not None else None, ' H =', iv.nstr(iv.mpf(H), 8))
    import certify_firstfound as CF
    steps = 0
    while True:
        Gs = [[chi(C[a], C[b]) for b in range(n)] for a in range(n)]
        decided(all(Gs[a][a] == 1 for a in range(n)) and all(Gs[a][b] == 0 for a in range(n) for b in range(a)), 'Gram unitriangular')
        S = [[Gs[min(a, b)][max(a, b)] if a != b else 2 for b in range(n)] for a in range(n)]
        hts = [ht(v) for v in C]
        # detector: rank-1 triple among all vectors
        tri = bfs_block.triple(S, n)
        decided(tri is None, 'no rank-1 triple at step %d' % steps)
        # R1 decided false
        for a, b in itertools.combinations(range(n), 2):
            al = S[a][b]
            if abs(al) >= 3:
                q = hts[a] * hts[a] - al * hts[a] * hts[b] + hts[b] * hts[b]
                decided((q != 0) is True, 'R1 false at step %d pair %s' % (steps, (a, b)))
        # outside vectors unchanged, block at front
        decided(all(C[j] == E[j] or C[j] == [-t for t in E[j]] for j in range(k, n)), 'outside vectors unmoved')
        if m is not None and all((hts[i] < m) is True for i in range(k)): break
        if steps >= Nmax: decided(False, 'replay window exceeded')
        C2, log, st = CF.interval_first_found(U, psi, C, 1, verbose=False)
        decided(st == 'running', 'move exists at step %d' % steps)
        (a, b), kind, al = log[0]
        decided(b < k, 'move at step %d is a block move %s' % (steps, (a, b)))
        C = C2; steps += 1
    print('   %d steps replayed: all block moves, no triple, R1 false; afterwards all block heights < m' % steps)
    return steps

# ================================================================ Part 4
print('=== Part 4: interval replays ===')
s_alg = iv.mpf(2) ** (iv.mpf(1) / (2 * (n + 1)))
replay(s_alg, '2^(1/%d)' % (2 * (n + 1)))
replay(iv.mpf(28) / 25, '28/25')

# ================================================================ Part 5
print('=== Part 5: exact exclusion of R1 at all later states ===')
fpoly = sympy.Poly(f, X); dgr = fpoly.degree()
def red(p): return sympy.Poly(sympy.rem(sympy.Poly(p, X), fpoly), X)
def coeffs(p):
    cs = red(p).all_coeffs(); cs = [0] * (dgr - len(cs)) + cs; return [sympy.Rational(t) for t in cs]
adj = (c - X * sympy.eye(n)).adjugate()
rowi = next(rr for rr in range(n) if any(sympy.rem(sympy.expand(adj[rr, t]), f, X) != 0 for t in range(n)))
lpX = [red(sympy.expand(adj[rowi, t])) for t in range(n)]                    # lambda_+ = lpX(rho), up to scalar
invX = sympy.invert(X, f, X)                                                # 1/rho as polynomial in rho
lmX = [red(sympy.expand(adj[rowi, t]).subs(X, invX)) for t in range(n)]       # lambda_- (up to scalar), in K
# check left-eigen property exactly in K
for vecX, lamX in ((lpX, X), (lmX, invX)):
    for t in range(n):
        lhs = sum(vecX[i].as_expr() * c[i, t] for i in range(n)); rhs = lamX * vecX[t].as_expr()
        decided(sympy.rem(sympy.expand(lhs - rhs), f, X) == 0, 'exact left eigenvector in K')
def kmul(p, q): return red(sympy.expand(p.as_expr() * q.as_expr()))
def lhat(vecX):
    # lambda(v) = <lhat, r(v)> on the block: solve with e_a0, e_b0 (rational 2x2), verify on all
    ya, yb = vecX[a0].as_expr(), vecX[b0].as_expr()
    z0 = red(sympy.expand((ya * rb[b0][1] - yb * rb[a0][1]) / det0)); z1 = red(sympy.expand((rb[a0][0] * yb - rb[b0][0] * ya) / det0))
    for i in range(k):
        decided(red(sympy.expand(z0.as_expr() * rb[i][0] + z1.as_expr() * rb[i][1] - vecX[i].as_expr())).is_zero, 'lambda kills P (exact)')
    return z0, z1
lpH, lmH = lhat(lpX), lhat(lmX)
for j in attached + [j for j in range(k, n) if j not in attached]:
    nu0 = red(sympy.expand(lmX[j].as_expr() * lpH[0].as_expr() - lpX[j].as_expr() * lmH[0].as_expr()))
    nu1 = red(sympy.expand(lmX[j].as_expr() * lpH[1].as_expr() - lpX[j].as_expr() * lmH[1].as_expr()))
    Mq = sympy.Matrix([coeffs(nu0), coeffs(nu1)])
    decided(Mq.rank() == 2, 'nu_%d has Q-independent coordinates => R1 never fires on (block vector, e_%d)' % (j, j))
for j1, j2 in itertools.combinations(range(k, n), 2):
    dd = red(sympy.expand(lpX[j1].as_expr() * lmX[j2].as_expr() - lmX[j1].as_expr() * lpX[j2].as_expr()))
    decided(not dd.is_zero, 'R1 never fires on the fixed pair (e_%d, e_%d)' % (j1, j2))
print('   block-block pairs have |A| <= 2 (PSD Cauchy-Schwarz) => R1 n/a')
print('ALL TUBULAR CHECKS PASSED')
