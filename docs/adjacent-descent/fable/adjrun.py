"""Self-contained simulator of the user's first-found adjacent descent (mpmath heights, exact integer vectors)
plus the shadow rules Pair, TS (all subsets of size >= 3 optional), ICC, R3, and a few diagnostics.
Mirrors user-impl/is_mutation_acyclic_adj.sage::descend_adjacent exactly (lexicographic pairs, sigma before
sigma^-1, wiggle reordering).  Vectors are rows (lists of ints); heights are row . beacon.
"""
import itertools
from fractions import Fraction
from mpmath import mp, mpf, matrix as mpm, eig

# ---------- linear algebra over Q (small sizes) ----------
def inv_unitri(U):
    n = len(U); M = [[Fraction(U[i][j]) for j in range(n)] for i in range(n)]
    I = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    for i in range(n - 1, -1, -1):
        for j in range(i + 1, n):
            f = M[i][j]
            if f:
                for k in range(n):
                    M[i][k] -= f * M[j][k]; I[i][k] -= f * I[j][k]
    return I

def matmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)] for i in range(n)]

def T(A): return [list(r) for r in zip(*A)]

def coxeter(U):
    """c = -U^{-1} U^T as Fractions (integer in fact)."""
    n = len(U)
    c = matmul(inv_unitri(U), T(U))
    return [[-c[i][j] for j in range(n)] for i in range(n)]

def rank_Q(rows):
    M = [[Fraction(x) for x in r] for r in rows]; rk = 0
    if not M: return 0
    ncol = len(M[0])
    for col in range(ncol):
        piv = next((r for r in range(rk, len(M)) if M[r][col] != 0), None)
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]
        for r in range(len(M)):
            if r != rk and M[r][col] != 0:
                f = M[r][col] / M[rk][col]
                M[r] = [a - f * b for a, b in zip(M[r], M[rk])]
        rk += 1
        if rk == len(M): break
    return rk

def nullspace_Q(M):
    """rational basis of {x : M x = 0} (M list of rows)."""
    rows = [[Fraction(x) for x in r] for r in M]; n = len(rows[0]); piv_cols = []; rk = 0
    for col in range(n):
        piv = next((r for r in range(rk, len(rows)) if rows[r][col] != 0), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        rows[rk] = [x / rows[rk][col] for x in rows[rk]]
        for r in range(len(rows)):
            if r != rk and rows[r][col] != 0:
                f = rows[r][col]; rows[r] = [a - f * b for a, b in zip(rows[r], rows[rk])]
        piv_cols.append(col); rk += 1
    free = [c for c in range(n) if c not in piv_cols]; basis = []
    for fcol in free:
        v = [Fraction(0)] * n; v[fcol] = Fraction(1)
        for i, pc in enumerate(piv_cols): v[pc] = -rows[i][fcol]
        basis.append(v)
    return basis

def charpoly_Q(M):
    """characteristic polynomial coefficients (highest first) via Faddeev-LeVerrier, Fractions."""
    n = len(M); I = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    Mf = [[Fraction(x) for x in r] for r in M]
    c = [Fraction(1)]; Mk = I
    for k in range(1, n + 1):
        Mk = matmul(Mf, Mk)
        tr = sum(Mk[i][i] for i in range(n))
        ck = -tr / k
        c.append(ck)
        Mk = [[Mk[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
    return c

def polyval_mat(coeffs, M):
    n = len(M); I = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    R = [[Fraction(0)] * n for _ in range(n)]
    for a in coeffs:
        R = matmul(R, M)
        for i in range(n): R[i][i] += a
    return R

# ---------- beacon ----------
def beacon(U, s, check_sign=True):
    """(beacon vector list of mpf, lam_plus, lam_minus, rho) at current mp.dps. Normalization: first nonzero entry 1;
    sign rule chi(x,x) > 0 for x = U^{-T}(lam+ + lam-)^T.  Raises on tie/complex."""
    n = len(U); c = coxeter(U)
    # left eigenvectors of c = right eigenvectors of c^T
    E, ER = eig(mpm([[mpf(c[j][i].numerator) / c[j][i].denominator for j in range(n)] for i in range(n)]))
    idx = sorted(range(n), key=lambda k: abs(E[k]))
    kp, km = idx[-1], idx[0]
    tol = mpf(10) ** (-mp.dps // 2)
    if abs(abs(E[idx[-2]]) - abs(E[kp])) < tol * abs(E[kp]): raise ValueError('eigen tie')
    if abs(E[kp].imag) > tol: raise ValueError('complex dominant')
    def norm(k):
        v = [ER[r, k].real for r in range(n)]; mx = max(abs(x) for x in v)
        f = next(x for x in v if abs(x) > tol * mx)
        return [x / f for x in v]
    vp, vm = norm(kp), norm(km)
    w = [vp[k] + vm[k] for k in range(n)]
    UiT = T(inv_unitri(U))
    x = [sum(mpf(UiT[i][j].numerator) / UiT[i][j].denominator * w[j] for j in range(n)) for i in range(n)]
    wx = sum(w[i] * x[i] for i in range(n))
    if check_sign and abs(wx) < tol * (1 + max(abs(t) for t in w)) ** 2: raise ValueError('wx = 0')
    if wx < 0: vm = [-t for t in vm]
    bv = [s * vp[k] + vm[k] / s for k in range(n)]
    return bv, vp, vm, E[kp].real

def default_s(n): return mpf(2) ** (mpf(1) / (2 * (n + 1)))

# ---------- the algorithm ----------
def gram(C, U):
    n = len(C)
    UC = [[sum(U[p][q] * C[b][q] for q in range(n)) for b in range(n)] for p in range(n)]   # (U C^T)[p][b]
    return [[sum(C[a][p] * UC[p][b] for p in range(n)) for b in range(n)] for a in range(n)]

def first_found(C, bv, U, G=None, strict_tol=None):
    """one step; returns (new C, (a,b), moved) or None if halted. strict_tol: relative tie tolerance (None = plain)."""
    n = len(C); G = G or gram(C, U)
    prec = [[False] * n for _ in range(n)]
    for a in reversed(range(n)):
        for b in range(a + 1, n):
            prec[a][b] = G[a][b] != 0 or any(prec[a][r] and prec[r][b] for r in range(a + 1, b))
    ht = lambda v: sum(v[k] * bv[k] for k in range(n))
    for a, b in itertools.combinations(range(n), 2):
        al = G[a][b]
        if al <= 0 or any(prec[a][r] and prec[r][b] for r in range(a + 1, b)): continue
        L = [r for r in range(a + 1, b) if prec[r][b]]; R = [r for r in range(a + 1, b) if not prec[r][b]]
        rows = [C[i] for i in list(range(a)) + L + [a, b] + R + list(range(b + 1, n))]
        p = a + len(L)
        for moved, pivot in ((b, a), (a, b)):
            r = [C[moved][k] - al * C[pivot][k] for k in range(n)]
            hm = ht(C[moved]); hr = ht(r)
            ok = abs(hr) < hm if strict_tol is None else abs(hr) < hm * (1 - strict_tol)
            if ok:
                v = [-x for x in r] if hr < 0 else r
                rows[p], rows[p + 1] = (v, C[a]) if moved == b else (C[b], v)
                return rows, (a, b), moved
    return None

def start_state(U, bv):
    n = len(U); C = [[int(i == j) for j in range(n)] for i in range(n)]
    return [[-x for x in v] if sum(v[k] * bv[k] for k in range(n)) < 0 else v for v in C]

# ---------- rules ----------
def sym(G): return [[G[a][b] + G[b][a] for b in range(len(G))] for a in range(len(G))]

def possig_count(M):
    """number of positive eigenvalues of a small symmetric rational matrix via Sylvester/LDL with pivoting fallback
    (use charpoly sign changes; exact Fractions)."""
    k = len(M); co = charpoly_Q(M)   # coefficients of det(tI - M)
    # Descartes on p(t): roots real; number of positive roots = sign changes in nonzero coefficients
    nz = [c for c in co if c != 0]
    return sum(1 for a, b in zip(nz, nz[1:]) if (a > 0) != (b > 0))

def rule_pair(S, h):
    n = len(h)
    for i in range(n):
        for j in range(i + 1, n):
            if h[i] ** 2 + h[j] ** 2 - S[i][j] * h[i] * h[j] <= 0: return (i, j)
    return None

def rule_ts(S, maxk=3):
    n = len(S)
    for k in range(3, maxk + 1):
        for Tt in itertools.combinations(range(n), k):
            if possig_count([[S[a][b] for b in Tt] for a in Tt]) <= 1: return Tt
    return None

def icc_vectors(C, S, h):
    n = len(C); zs = []
    for i in range(n):
        for j in range(i + 1, n):
            if S[i][j] <= -2: zs.append(([C[i][k] + C[j][k] for k in range(n)], (i, j, '+')))
            elif S[i][j] == 2:
                d = [C[i][k] - C[j][k] for k in range(n)]
                if h[i] - h[j] < 0: d = [-t for t in d]
                zs.append((d, (i, j, '-')))
    return zs

def rule_icc(C, S, h, A0):
    zs = icc_vectors(C, S, h); n = len(C)
    Af = lambda x, y: sum(x[p] * A0[p][q] * y[q] for p in range(n) for q in range(n) if A0[p][q])
    for a in range(len(zs)):
        for b in range(a + 1, len(zs)):
            if Af(zs[a][0], zs[b][0]) > 0: return (zs[a][1], zs[b][1])
    return None

def V_basis(U):
    """rational basis of V = ker h(c), h = chi_c / lcm(f, f*), f = min poly of rho. Computed as: V = sum of
    generalized eigenspaces for eigenvalues that are NOT Galois conjugates of rho or 1/rho.  We get f by
    factoring chi_c over Q with sympy."""
    import sympy
    n = len(U); c = coxeter(U); co = charpoly_Q(c)
    t = sympy.symbols('t')
    chi = sum(sympy.Rational(a.numerator, a.denominator) * t ** (n - i) for i, a in enumerate(co))
    facs = sympy.factor_list(chi)[1]
    # find the factor containing the dominant root
    roots = []
    for f, mult in facs:
        rts = sympy.Poly(f, t).nroots(n=50)
        roots.append((f, mult, max(abs(complex(r)) for r in rts)))
    fdom = max(roots, key=lambda x: x[2])[0]
    fstar = sympy.Poly(sympy.expand(t ** sympy.degree(fdom, t) * fdom.subs(t, 1 / t)), t)
    fdomP = sympy.Poly(fdom, t)
    fstar = sympy.Poly(fstar.as_expr() / fstar.LC(), t)
    L = sympy.lcm(fdomP, fstar)
    h = sympy.Poly(sympy.quo(sympy.Poly(chi, t), L), t)
    hco = [Fraction(int(sympy.numer(a)), int(sympy.denom(a))) for a in h.all_coeffs()]
    H = polyval_mat(hco, c)
    return nullspace_Q(H), sympy.factor(chi), h.as_expr()

def in_span_Q(vecs, v):
    return rank_Q(vecs + [v]) == rank_Q(vecs)

def rule_r3(C, S, U, Vb, maxk=None):
    """R3: subset S with A|S psd (all eigenvalues >= 0, singular) and (1 - c_S) span(S) subset of V."""
    n = len(C); maxk = maxk or n
    if not Vb: return None
    for k in range(2, maxk + 1):
        for Tt in itertools.combinations(range(n), k):
            M = [[S[a][b] for b in Tt] for a in Tt]
            co = charpoly_Q(M)
            # psd iff all coefficients of det(tI - M) alternate weakly in sign and det == 0
            if co[-1] != 0: continue
            signs_ok = all((co[i] == 0) or ((co[i] > 0) == (i % 2 == 0)) for i in range(len(co)))
            if not signs_ok: continue
            US = [[sum(C[a][p] * U[p][q] * C[b][q] for p in range(n) for q in range(n)) for b in Tt] for a in Tt]
            cS = coxeter(US)                      # block Coxeter in the basis Tt
            I = [[Fraction(int(i == j)) for j in range(k)] for i in range(k)]
            onemc = [[I[i][j] - cS[i][j] for j in range(k)] for i in range(k)]
            # image of (1 - c_S): vectors sum_j (1-c_S)[i][j] C[Tt[j]] ... apply to each basis vector (rows act)
            imgs = []
            for i in range(k):
                row = onemc[i]
                imgs.append([sum(row[j] * C[Tt[j]][q] for j in range(k)) for q in range(n)])
            if all(in_span_Q(Vb, [Fraction(x) for x in v]) for v in imgs if any(v)):
                return Tt
    return None

# ---------- driver ----------
def run(U, s=None, cap=300, dps=200, rules=('pair', 'ts', 'icc'), log=None, Vb=None, ts_maxk=3, verbose=False):
    mp.dps = dps; n = len(U)
    s = default_s(n) if s is None else s
    bv, lp, lm, rho = beacon(U, s)
    A0 = [[U[i][j] + U[j][i] for j in range(n)] for i in range(n)]
    C = start_state(U, bv); first = {}; hist = []
    for st in range(cap + 1):
        G = gram(C, U); S = sym(G); h = [sum(C[i][k] * bv[k] for k in range(n)) for i in range(n)]
        if 'pair' in rules and 'pair' not in first and rule_pair(S, h): first['pair'] = st
        if 'ts' in rules and 'ts' not in first and rule_ts(S, ts_maxk): first['ts'] = st
        if 'icc' in rules and 'icc' not in first and rule_icc(C, S, h, A0): first['icc'] = st
        if 'r3' in rules and 'r3' not in first and Vb is not None and rule_r3(C, S, U, Vb): first['r3'] = st
        if log: log(st, C, G, S, h)
        hist.append((st, max(abs(S[a][b]) for a in range(n) for b in range(a + 1, n)), min(h), max(h)))
        nxt = first_found(C, bv, U, G)
        if nxt is None:
            obt = all(G[a][b] <= 0 for a in range(n) for b in range(a + 1, n))
            return ('obtuse' if obt else 'stall'), st, first, hist, C
        C = nxt[0]
    return 'cap', cap, first, hist, C
