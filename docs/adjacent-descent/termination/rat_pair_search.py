"""Search for U (rank 4) and RATIONAL-square s^2 at which the start pair (0,1) satisfies the pair hypothesis
psi_s(eps0 e0) = mu psi_s(eps1 e1), mu = mu_+-(alpha), alpha = |U01| >= 3  (Sage normalization, sign rule).
Then the user's first-found rule takes the pair move at (0,1) forever (it is the first pair it checks).
Exact arithmetic in Q(sqrt D), where rho is quadratic: chi_c = f g with f quadratic.
usage: rat_pair_search.py B   (entries in [-B, B])"""
import sys, itertools, math
from fractions import Fraction as Fr
B = int(sys.argv[1]); n = 4

def sqfree(m):
    m = abs(m); out = 1; p = 2
    while p * p <= m:
        while m % (p * p) == 0: m //= p * p
        if m % p == 0: out *= p; m //= p
        p += 1
    return out * m

class QD:
    """a + b sqrt(D)"""
    D = None
    __slots__ = ('a', 'b')
    def __init__(s, a, b=0): s.a = Fr(a); s.b = Fr(b)
    def __add__(s, o): o = o if isinstance(o, QD) else QD(o); return QD(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __neg__(s): return QD(-s.a, -s.b)
    def __sub__(s, o): return s + (-(o if isinstance(o, QD) else QD(o)))
    def __rsub__(s, o): return QD(o) - s
    def __mul__(s, o):
        o = o if isinstance(o, QD) else QD(o); return QD(s.a * o.a + QD.D * s.b * o.b, s.a * o.b + s.b * o.a)
    __rmul__ = __mul__
    def conj(s): return QD(s.a, -s.b)
    def norm(s): return s.a * s.a - QD.D * s.b * s.b
    def __truediv__(s, o):
        o = o if isinstance(o, QD) else QD(o); nn = o.norm(); c = s * o.conj(); return QD(c.a / nn, c.b / nn)
    def iszero(s): return s.a == 0 and s.b == 0
    def f(s): return float(s.a) + float(s.b) * math.sqrt(QD.D)

def inv_unitri(U):
    X = [[int(i == j) for j in range(n)] for i in range(n)]
    for j in range(n):
        for i in range(j - 1, -1, -1): X[i][j] = -sum(U[i][k] * X[k][j] for k in range(i + 1, j + 1))
    return X

def left_null(M):
    """row v with v M = 0, first nonzero entry 1; M over QD. Gaussian elimination on M^T."""
    A = [[M[j][i] for j in range(n)] for i in range(n)]
    piv = []; r = 0
    for col in range(n):
        p = next((i for i in range(r, n) if not A[i][col].iszero()), None)
        if p is None: continue
        A[r], A[p] = A[p], A[r]
        for i in range(n):
            if i != r and not A[i][col].iszero():
                fct = A[i][col] / A[r][col]; A[i] = [A[i][j] - fct * A[r][j] for j in range(n)]
        piv.append(col); r += 1
    free = [j for j in range(n) if j not in piv]
    if len(free) != 1: return None
    fr = free[0]; v = [QD(0)] * n; v[fr] = QD(1)
    for i, col in enumerate(piv): v[col] = -(A[i][fr] / A[i][col])
    first = next(x for x in v if not x.iszero())
    return [x / first for x in v]

def is_sq(q):
    q = Fr(q)
    if q <= 0: return False
    a, b = q.numerator, q.denominator; ra, rb = math.isqrt(a), math.isqrt(b)
    return ra * ra == a and rb * rb == b

def sig(U):
    import numpy  # not used
cnt = 0; hits = []
rng = range(-B, B + 1)
for vals in itertools.product(rng, repeat=6):
    if abs(vals[0]) < 3: continue
    U = [[1, vals[0], vals[1], vals[2]], [0, 1, vals[3], vals[4]], [0, 0, 1, vals[5]], [0, 0, 0, 1]]
    Ui = inv_unitri(U)
    c = [[-sum(Ui[i][k] * U[j][k] for k in range(n)) for j in range(n)] for i in range(n)]
    t1 = sum(c[i][i] for i in range(n))
    c2 = sum(c[i][k] * c[k][i] for i in range(n) for k in range(n))
    t2 = (t1 * t1 - c2) // 2
    # chi = x^4 - t1 x^3 + t2 x^2 - t1 x + 1. Try (x^2 - m x + 1)(x^2 - m' x + 1)
    disc = t1 * t1 - 4 * (t2 - 2)
    facs = []
    if disc >= 0 and math.isqrt(disc) ** 2 == disc:
        r = math.isqrt(disc); m1, m2 = (t1 + r) // 2, (t1 - r) // 2
        if (t1 + r) % 2 == 0: facs = [(m1, m2, 1)]
    if t1 == 0 and t2 < -2 and math.isqrt(-2 - t2) ** 2 == -2 - t2:   # (x^2 - m x - 1)(x^2 + m x - 1)
        facs.append((math.isqrt(-2 - t2), None, -1))
    for (m, mo, e) in facs:
        if e == 1:
            # rho from the factor with the larger |m|
            if abs(m) < abs(mo): m, mo = mo, m
            if abs(m) <= 2 or abs(m) == abs(mo): continue
            Dq = m * m - 4
            rho_a, rho_b = Fr(m, 2), Fr(1, 2)        # rho = (m + sign(m) sqrt(m^2-4))/2
            if m < 0: rho_b = -rho_b
        else:
            Dq = m * m + 4
            if m == 0: continue
            rho_a, rho_b = Fr(m, 2), Fr(1, 2)        # root of x^2 - m x - 1 with larger |.|
            if m < 0: rho_b = -rho_b
        D = sqfree(Dq); al = abs(vals[0])
        if sqfree(al * al - 4) != D: continue
        sc = math.isqrt(Dq // D)                     # sqrt(Dq) = sc sqrt(D)
        QD.D = D
        rho = QD(rho_a, rho_b * sc); rinv = QD(1) / rho
        lp = left_null([[QD(c[i][j]) - (rho if i == j else 0) for j in range(n)] for i in range(n)])
        lm = left_null([[QD(c[i][j]) - (rinv if i == j else 0) for j in range(n)] for i in range(n)])
        if lp is None or lm is None: continue
        # sign rule: chi_U(x,x) > 0 for x = U^{-T}(lp+lm)
        w = [lp[k].f() + lm[k].f() for k in range(n)]
        UiT = [[Ui[j][i] for j in range(n)] for i in range(n)]
        x = [sum(UiT[i][j] * w[j] for j in range(n)) for i in range(n)]
        cxx = sum(x[i] * U[i][j] * x[j] for i in range(n) for j in range(n))
        if abs(cxx) < 1e-9: continue
        eta = 1 if cxx > 0 else -1
        lm = [eta * t for t in lm]
        k2 = math.isqrt((al * al - 4) // D)          # sqrt(al^2-4) = k2 sqrt(D)
        sg = 1 if vals[0] > 0 else -1
        for mu in (QD(Fr(al, 2), Fr(k2, 2)), QD(Fr(al, 2), Fr(-k2, 2))):
            den = lp[0] - sg * mu * lp[1]
            if den.iszero(): continue
            s2 = -(lm[0] - sg * mu * lm[1]) / den
            cnt += 1
            if s2.b == 0 and s2.a > 0:
                hits.append((U, m, e, str(s2.a), is_sq(s2.a)))
                print('HIT', U, 'f-type', e, 'm', m, 'D', D, 'mu', (str(mu.a), str(mu.b)), 's^2 =', s2.a, 'square' if is_sq(s2.a) else '', flush=True)
print('B', B, 'pair conditions tested', cnt, 'hits', len(hits), 'square hits', sum(h[-1] for h in hits))
