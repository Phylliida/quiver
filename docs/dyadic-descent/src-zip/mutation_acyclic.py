#!/usr/bin/env python3
"""Decide whether a quiver is mutation-acyclic: exact arithmetic, guaranteed termination.

Implements the bounded axis walk of writeup/acyclicity.tex (Section 6: Algorithm 4' and the remark on the implemented
variant). All arithmetic is exact. Integers are Python big integers. Numbers in Q(rho) are integer polynomials in rho,
where rho is given by an integer polynomial and an isolating interval with dyadic endpoints. Signs are decided by
interval evaluation, with an exact zero test (gcd with the defining polynomial). There is no floating point.

Every loop has an explicit bound, so decide() always terminates and answers 'YES' or 'NO'.
Every YES answer also comes with an explicit mutation sequence from the input to an acyclic quiver.
  * YES answers carry a certificate that verify_certificate() re-checks independently: c-vectors satisfying the
    Speyer-Thomas conditions (arXiv:1203.0277, Thms 1.4 and 7.2), or an explicit mutation sequence in finite type.
  * NO answers rest on Theorem D of the write-up, whose proof uses Theorem M and the spectral facts (H5), and in the
    default mode on the selection theorem (Theorem 1 of docs/moonshots/select, with Lemma D; writeup Section 7).
The default mode selects the one relevant class of orders in polynomial time (SELECT: one order of Lambda(B) from a
linear system and Bellman-Ford, then the Perron rule) and runs the descents at that class only.

Command line:
    python3 mutation_acyclic.py '[[0,1,-2],[-1,0,1],[2,-1,0]]'
    python3 mutation_acyclic.py --upper 1,2,-2,0,-2,2          # (b_12, b_13, ..., b_1n, b_23, ..., b_{n-1,n})
    python3 mutation_acyclic.py --selftest
"""
import sys, itertools, json, ast, random, time, argparse
from functools import cmp_to_key
from fractions import Fraction
from collections import deque
from math import factorial, isqrt, floor, ceil


# ======================================================================================================================
# integer matrices
# ======================================================================================================================

def mat_mul(A, B):
    Bt = list(zip(*B))
    return [[sum(a * b for a, b in zip(r, c)) for c in Bt] for r in A]

def transpose(A):
    return [list(r) for r in zip(*A)]

def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]

def inv_unitri(U):
    n = len(U); X = [[0] * n for _ in range(n)]
    for j in range(n):
        for i in range(n - 1, -1, -1):
            X[i][j] = int(i == j) - sum(U[i][k] * X[k][j] for k in range(i + 1, n))
    return X

def frac_det(A):
    n = len(A); M = [[Fraction(x) for x in r] for r in A]; d = Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None: return Fraction(0)
        if p != c: M[c], M[p] = M[p], M[c]; d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            if M[r][c] != 0:
                f = M[r][c] / M[c][c]; M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return d

def int_inverse(G):
    n = len(G); A = [[Fraction(x) for x in r] + [Fraction(int(i == j)) for j in range(n)] for i, r in enumerate(G)]
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None: return None
        A[c], A[p] = A[p], A[c]
        d = A[c][c]; A[c] = [x / d for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]; A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    X = [r[n:] for r in A]
    if any(x.denominator != 1 for r in X for x in r): return None
    return [[int(x) for x in r] for r in X]


# ======================================================================================================================
# quivers
# ======================================================================================================================

def check_skew(B):
    n = len(B)
    if any(len(r) != n for r in B): raise ValueError("B must be square")
    for i in range(n):
        for j in range(n):
            if not isinstance(B[i][j], int): raise ValueError("B must have integer entries")
            if B[i][j] != -B[j][i]: raise ValueError("B must be skew-symmetric")

def from_upper(q, n=None):
    if n is None: n = int(round((1 + (1 + 8 * len(q)) ** 0.5) / 2))
    if n * (n - 1) // 2 != len(q): raise ValueError("upper tuple has wrong length")
    B = [[0] * n for _ in range(n)]; p = 0
    for i in range(n):
        for j in range(i + 1, n):
            B[i][j] = q[p]; B[j][i] = -q[p]; p += 1
    return B

def upper(B):
    n = len(B); return tuple(B[i][j] for i in range(n) for j in range(i + 1, n))

def mutate(B, k):
    n = len(B); B2 = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == k or j == k: B2[i][j] = -B[i][j]
            else:
                a, b = B[i][k], B[k][j]
                B2[i][j] = B[i][j] + (a * b if (a > 0 and b > 0) else (-a * b if (a < 0 and b < 0) else 0))
    return B2

def is_acyclic(B):
    n = len(B); rem = set(range(n))
    while rem:
        src = [v for v in sorted(rem) if all(B[w][v] <= 0 for w in rem)]
        if not src: return False
        rem.discard(src[0])
    return True

def components(B):
    n = len(B); seen = set(); comps = []
    for s0 in range(n):
        if s0 in seen: continue
        comp = [s0]; seen.add(s0); st = [s0]
        while st:
            i = st.pop()
            for j in range(n):
                if B[i][j] and j not in seen: seen.add(j); comp.append(j); st.append(j)
        comps.append(sorted(comp))
    return comps

def is_connected(B):
    return len(components(B)) <= 1

def canonical(B):
    n = len(B); best = None
    for p in itertools.permutations(range(n)):
        t = tuple(B[p[i]][p[j]] for i in range(n) for j in range(i + 1, n))
        if best is None or t < best: best = t
    return best

def reflection_class(B0):
    """canonical representative of the sink/source reflection class of an acyclic quiver (Caldero-Keller)."""
    n = len(B0); seen = {canonical(B0)}; stack = [B0]
    while stack:
        X = stack.pop()
        for v in range(n):
            if all(X[v][w] <= 0 for w in range(n)) or all(X[v][w] >= 0 for w in range(n)):
                Y = mutate(X, v); cY = canonical(Y)
                if cY not in seen: seen.add(cY); stack.append(Y)
    return min(seen)

def companion(B, order):
    n = len(B)
    return [[1 if a == b else (-B[order[a]][order[b]] if a < b else 0) for b in range(n)] for a in range(n)]

def coxeter(U):
    return [[-x for x in r] for r in mat_mul(inv_unitri(U), transpose(U))]

def coxeter_inverse(U):
    return [[-x for x in r] for r in mat_mul(transpose(inv_unitri(U)), U)]

def sym(U):
    n = len(U); return [[U[i][j] + U[j][i] for j in range(n)] for i in range(n)]

def proper_cyclic_orders(B):
    n = len(B); res = []
    for rest in itertools.permutations(range(1, n)):
        perm = (0,) + rest; pos = {v: i for i, v in enumerate(perm)}; ok = True
        for v in range(n):
            ins = [a for a in range(n) if B[a][v] > 0]; outs = [b for b in range(n) if B[v][b] > 0]
            for a in ins:
                for b in outs:
                    if not ((pos[v] - pos[a]) % n < (pos[b] - pos[a]) % n): ok = False; break
                if not ok: break
            if not ok: break
        if ok: res.append(perm)
    return res

def proper_rotations(B):
    n = len(B); out = []; seen = set()
    for p in proper_cyclic_orders(B):
        for r in range(n):
            o = tuple(p[r:] + p[:r])
            if o not in seen: seen.add(o); out.append(o)
    return out


# ======================================================================================================================
# polynomials: integer coefficient lists, lowest degree first
# ======================================================================================================================

def ptrim(p):
    p = list(p)
    while p and p[-1] == 0: p.pop()
    return p

def padd(a, b):
    n = max(len(a), len(b))
    return ptrim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])

def psub(a, b):
    return padd(a, [-x for x in b])

def pscale(a, k):
    return ptrim([k * x for x in a]) if k else []

def pmul(a, b):
    if not a or not b: return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): r[i + j] += x * y
    return ptrim(r)

def pderiv(a):
    return ptrim([i * a[i] for i in range(1, len(a))])

def pdivmod_monic(a, h):
    """quotient and remainder of the integer polynomial a by the monic integer polynomial h."""
    a = list(a); d = len(h) - 1; q = [0] * max(0, len(a) - d)
    for i in range(len(a) - 1, d - 1, -1):
        c = a[i]
        if c:
            q[i - d] = c
            for j in range(d + 1): a[i - d + j] -= c * h[j]
    return ptrim(q), ptrim(a[:d])

def pmod_monic(a, h):
    return pdivmod_monic(a, h)[1]

def lin(coeffs, polys):
    """sum_k coeffs[k] * polys[k]."""
    r = []
    for c, p in zip(coeffs, polys):
        if c: r = padd(r, pscale(p, c))
    return r

# rational polynomials (Fraction coefficients), only for gcds and Sturm sequences
def qtrim(p):
    p = list(p)
    while p and p[-1] == 0: p.pop()
    return p

def qdivmod(a, b):
    a = [Fraction(x) for x in a]; b = qtrim([Fraction(x) for x in b]); q = [Fraction(0)] * max(0, len(a) - len(b) + 1)
    while len(qtrim(a)) >= len(b):
        a = qtrim(a); c = a[-1] / b[-1]; s = len(a) - len(b); q[s] = c
        for j in range(len(b)): a[s + j] -= c * b[j]
        a = qtrim(a)
        if not a: break
    return qtrim(q), qtrim(a)

def qgcd(a, b):
    a, b = qtrim([Fraction(x) for x in a]), qtrim([Fraction(x) for x in b])
    while b:
        a, b = b, qdivmod(a, b)[1]
    return [x / a[-1] for x in a] if a else []

def qeval(p, x):
    r = Fraction(0)
    for c in reversed(p): r = r * x + c
    return r

def to_int_poly(p):
    """positive multiple of a rational polynomial with coprime integer coefficients."""
    from math import gcd
    den = 1
    for c in p: den = den * Fraction(c).denominator // gcd(den, Fraction(c).denominator)
    q = [int(Fraction(c) * den) for c in p]; g = 0
    for c in q: g = gcd(g, c)
    return [c // g for c in q] if g else q


# ======================================================================================================================
# characteristic polynomial, adjugate, cyclotomic factors, root isolation
# ======================================================================================================================

def fl_adjugate(c):
    """Faddeev-LeVerrier: charpoly f of c (lowest degree first, monic) and integer matrices B_0..B_{n-1} with
    adj(x I - c) = sum_k x^(n-1-k) B_k."""
    n = len(c); Bs = [identity(n)]; a = [1]
    for k in range(1, n + 1):
        AB = mat_mul(c, Bs[-1]); tr = sum(AB[i][i] for i in range(n))
        assert tr % k == 0
        ak = -tr // k; a.append(ak)
        if k < n: Bs.append([[AB[i][j] + (ak if i == j else 0) for j in range(n)] for i in range(n)])
    return a[::-1], Bs

_CYC = {}
def cyclotomic(d):
    if d not in _CYC:
        p = [-1] + [0] * (d - 1) + [1]
        for e in range(1, d):
            if d % e == 0:
                p, r = pdivmod_monic(p, cyclotomic(e)); assert not r
        _CYC[d] = p
    return _CYC[d]

def strip_cyclotomic(f):
    """remove all cyclotomic factors; phi(d) >= sqrt(d/2), so d <= 2 n^2 suffices."""
    g = list(f); n = len(f) - 1
    for d in range(1, 2 * n * n + 3):
        c = cyclotomic(d)
        if len(c) - 1 > n: continue
        while len(g) >= len(c):
            q, r = pdivmod_monic(g, c)
            if r: break
            g = q
    return g

def squarefree_part(g):
    """g / gcd(g, g') for a monic integer polynomial g; the result is monic with integer coefficients."""
    d = qgcd(g, pderiv(g))
    if len(d) <= 1: return list(g)
    q, r = qdivmod(g, d); assert not r
    assert all(x.denominator == 1 for x in q)
    return [int(x) for x in q]

def sturm_sequence(h):
    seq = [[Fraction(x) for x in h], [Fraction(x) for x in pderiv(h)]]
    while len(seq[-1]) > 1:
        r = qdivmod(seq[-2], seq[-1])[1]
        if not r: break
        seq.append([-x for x in r])
    return seq

def sign_changes(seq, x):
    vals = [v for v in (qeval(p, x) for p in seq) if v != 0]
    return sum(1 for u, v in zip(vals, vals[1:]) if (u > 0) != (v > 0))

def largest_root_above_one(h):
    """isolating interval (lo, hi) with dyadic endpoints for the largest real root of h, if that root is > 1."""
    seq = sturm_sequence(h); B = Fraction(1 + max(abs(x) for x in h[:-1]))
    count = lambda a, b: sign_changes(seq, a) - sign_changes(seq, b)
    if count(Fraction(1), B) == 0: return None
    lo, hi = Fraction(1), B
    while count(lo, hi) > 1:
        mid = (lo + hi) / 2
        if count(mid, hi) >= 1: lo = mid
        else: hi = mid
    return lo, hi


class Rho:
    """the real algebraic number rho > 1: a monic squarefree integer polynomial h and an isolating interval
    [L/2^k, H/2^k] with h(L/2^k) h(H/2^k) < 0. Elements of Q(rho) are integer polynomials in rho."""

    TRY = 48

    def __init__(self, h, lo, hi):
        self.h = list(h); self.d = len(h) - 1
        k = 0
        while (lo * 2 ** k).denominator != 1 or (hi * 2 ** k).denominator != 1: k += 1
        self.k = k; self.L = int(lo * 2 ** k); self.H = int(hi * 2 ** k)
        self.sL = self._sgn_at(self.h, self.L)
        assert self.sL != 0 and self._sgn_at(self.h, self.H) == -self.sL

    def _num_at(self, p, X):
        """numerator of p(X/2^k), over the denominator 2^(k deg p)."""
        e = len(p) - 1; k = self.k
        return sum(c * X ** i << (k * (e - i)) for i, c in enumerate(p) if c)

    def _sgn_at(self, p, X):
        v = self._num_at(p, X); return (v > 0) - (v < 0)

    def refine(self):
        M = self.L + self.H; self.k += 1; self.L *= 2; self.H *= 2
        s = self._sgn_at(self.h, M); assert s != 0
        if s == self.sL: self.L = M
        else: self.H = M

    def refine_to(self, bits):
        while (self.H - self.L) << bits > 1 << self.k: self.refine()

    def lo(self): return Fraction(self.L, 1 << self.k)
    def hi(self): return Fraction(self.H, 1 << self.k)

    def bounds(self, p):
        """rational interval containing p(rho) (p(rho) is monotone in each coefficient sign class, rho > 0)."""
        if not p: return Fraction(0), Fraction(0)
        e = len(p) - 1; k = self.k; lo = hi = 0
        for i, c in enumerate(p):
            if c:
                a = c * self.L ** i << (k * (e - i)); b = c * self.H ** i << (k * (e - i))
                if c > 0: lo += a; hi += b
                else: lo += b; hi += a
        den = 1 << (k * e)
        return Fraction(lo, den), Fraction(hi, den)

    def reduce(self, p):
        return pmod_monic(p, self.h)

    def is_zero(self, p):
        p = self.reduce(p)
        if not p: return True
        g = qgcd(p, self.h)
        if len(g) <= 1: return False
        gi = to_int_poly(g)
        return self._sgn_at(gi, self.L) * self._sgn_at(gi, self.H) < 0

    def sign(self, p):
        p = self.reduce(p)
        if not p: return 0
        for t in range(self.TRY):
            lo, hi = self.bounds(p)
            if lo > 0: return 1
            if hi < 0: return -1
            self.refine()
        if self.is_zero(p): return 0
        while True:
            lo, hi = self.bounds(p)
            if lo > 0: return 1
            if hi < 0: return -1
            self.refine()

    def abs_lo(self, p):
        """a positive lower bound for |p(rho)| (p(rho) must be nonzero), tight within a factor 9/8."""
        p = self.reduce(p); assert self.sign(p) != 0
        while True:
            lo, hi = self.bounds(p)
            if lo > 0 and 8 * (hi - lo) <= lo: return lo
            if hi < 0 and 8 * (hi - lo) <= -hi: return -hi
            self.refine()

    def abs_hi(self, p):
        lo, hi = self.bounds(self.reduce(p)); return max(abs(lo), abs(hi))


def strictly_dominant(f, R):
    """exact Schur-Cohn test: all roots of f(rho x)/(x - 1) lie in the open unit disk, i.e. rho is a simple root of
    f and every other root has modulus < rho."""
    n = len(f) - 1
    F = [([0] * i + [f[i]]) if f[i] else [] for i in range(n + 1)]
    Q = [None] * n; Q[n - 1] = F[n]
    for i in range(n - 1, 0, -1): Q[i - 1] = padd(F[i], Q[i])
    if R.sign(padd(F[0], Q[0])) != 0: return False
    a = [R.reduce(q) for q in Q]
    while len(a) > 1:
        d = len(a) - 1; a0, ad = a[0], a[d]
        if R.sign(pmul(psub(ad, a0), padd(ad, a0))) <= 0: return False
        a = [R.reduce(psub(pmul(ad, a[i + 1]), pmul(a0, a[d - 1 - i]))) for i in range(d)]
    return True


# ======================================================================================================================
# outward-rounded dyadic interval matrices (for the certificate window)
# ======================================================================================================================

def _rd(x, P): return Fraction(floor(x * (1 << P)), 1 << P)
def _ru(x, P): return Fraction(ceil(x * (1 << P)), 1 << P)

def iv_mul(a, b, P):
    ps = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]); return (_rd(min(ps), P), _ru(max(ps), P))

def iv_div(a, b):
    assert b[0] > 0 or b[1] < 0
    qs = (a[0] / b[0], a[0] / b[1], a[1] / b[0], a[1] / b[1]); return (min(qs), max(qs))

def ivmat_mul(X, Y, P):
    n = len(X); m = len(Y[0]); out = []
    for i in range(n):
        row = []
        for j in range(m):
            lo = hi = Fraction(0)
            for k in range(len(Y)):
                p = iv_mul(X[i][k], Y[k][j], P); lo += p[0]; hi += p[1]
            row.append((_rd(lo, P), _ru(hi, P)))
        out.append(row)
    return out

def ivmat_norm(X):
    return max(sum(max(abs(a), abs(b)) for a, b in row) for row in X) if X else Fraction(0)

def iroot_ceil(x, p):
    """smallest integer r >= 0 with r^p >= x."""
    if x <= 1: return max(x, 0)
    r = 1 << ((x.bit_length() + p - 1) // p)
    while True:
        s = ((p - 1) * r + x // r ** (p - 1)) // p
        if s >= r: break
        r = s
    while r ** p > x: r -= 1
    while r ** p < x: r += 1
    return r


# ======================================================================================================================
# one linear order
# ======================================================================================================================

class ExactOrder:
    """data for one linear order sigma: companion U, Coxeter matrix c, and, if c has a strictly dominant real
    eigenvalue rho > 1 (type 'wild'), the eigen-functionals lam_+, lam_- and eigenvectors y_+, y_- as integer
    polynomials in rho. Other types: 'unit' (cyclotomic characteristic polynomial) and 'none'."""

    def __init__(self, B, order, dominance=True):
        self.order = tuple(order); n = len(B); self.n = n
        self.U = companion(B, order); self.c = coxeter(self.U); self.ci = coxeter_inverse(self.U)
        f, Bs = fl_adjugate(self.c); self.f = f
        self._pow = {0: identity(n)}; self._gel = {}
        spec = ExactOrder._spectral(f, dominance)   # depends only on f (shared by orders with congruent companions)
        if spec in ('unit', 'none'): self.type = spec; return
        R = spec; self.R = R
        # adj(rho I - c)_{ij} = sum_d (B_{n-1-d})_{ij} rho^d ;  rho^{n-1} adj(rho^{-1} I - c)_{ij} = sum_d (B_d)_{ij} rho^d
        Pp = [[R.reduce(ptrim([Bs[n - 1 - d][i][j] for d in range(n)])) for j in range(n)] for i in range(n)]
        Pm = [[R.reduce(ptrim([Bs[d][i][j] for d in range(n)])) for j in range(n)] for i in range(n)]
        def nonzero_row(P): return next(P[i] for i in range(n) if any(R.sign(e) for e in P[i]))
        def nonzero_col(P): return next([P[i][j] for i in range(n)] for j in range(n) if any(R.sign(P[i][j]) for i in range(n)))
        self.lp, self.yp = nonzero_row(Pp), nonzero_col(Pp)
        self.lm, self.ym = nonzero_row(Pm), nonzero_col(Pm)
        # relative sign: chi_U(x, x) > 0 for lam_+ + lam_- = chi_U(x, -)
        Ui = inv_unitri(self.U); ph = [padd(a, b) for a, b in zip(self.lp, self.lm)]; q = []
        for j in range(n):
            for k in range(n):
                if Ui[j][k]: q = padd(q, pscale(pmul(ph[j], ph[k]), Ui[j][k]))
        sq = R.sign(q)
        if sq == 0: self.type = 'none'; return
        if sq < 0: self.lm = [pscale(p, -1) for p in self.lm]
        self.type = 'wild'

    _spec_cache = {}; _grid_cache = {}

    @staticmethod
    def _spectral(f, dominance=True):
        """'unit', 'none', or the Rho of a strictly dominant real root rho > 1 of f; cached by f. With
        dominance=False the largest real root rho > 1 is returned if it is a simple root of f, without the Schur-Cohn
        test, whose bit sizes grow exponentially with n (audit2 fix 6). SELECT uses this: at a mutation-acyclic input rho is strictly dominant
        anyway (H5), and orders built this way are never given to gelfand() or window(), which need the gap."""
        key = (tuple(f), dominance)
        if key not in ExactOrder._spec_cache:
            g = strip_cyclotomic(f)
            if len(g) <= 1: res = 'unit'
            else:
                h = squarefree_part(g); iv = largest_root_above_one(h)
                if iv is None: res = 'none'
                else:
                    R = Rho(h, *iv)
                    if dominance: res = R if strictly_dominant(f, R) else 'none'
                    else: res = R if R.sign(R.reduce(pderiv(f))) != 0 else 'none'   # rho simple (H5)
            if len(ExactOrder._spec_cache) > 10000: ExactOrder._spec_cache.clear(); ExactOrder._grid_cache.clear()
            ExactOrder._spec_cache[key] = res
        return ExactOrder._spec_cache[key]

    def power(self, m):
        """c^m as an exact integer matrix (m may be negative); computed iteratively and cached."""
        if m not in self._pow:
            step = 1 if m > 0 else -1; M = self.c if m > 0 else self.ci
            j = m
            while j - step not in self._pow: j -= step
            for i in range(j, m + step, step): self._pow[i] = mat_mul(M, self._pow[i - step])
        return self._pow[m]

    def grid(self):
        """2n+1 rational values s_j with s_j^(8(2n+1)) in [rho^(8j-1), rho^(8j+1)], j = 0..2n (cached by f)."""
        key = (tuple(self.f), self.n)
        if key not in ExactOrder._grid_cache: ExactOrder._grid_cache[key] = self._grid()
        return list(ExactOrder._grid_cache[key])

    def _grid(self):
        n = self.n; K = 8 * (2 * n + 1); R = self.R; out = [Fraction(1)]
        for j in range(1, 2 * n + 1):
            while True:
                Tlo, Thi = R.hi() ** (8 * j - 1), R.lo() ** (8 * j + 1)
                if Tlo < Thi: break
                R.refine()
            a, b = Fraction(1), R.hi()
            while True:
                m = (a + b) / 2; v = m ** K
                if v < Tlo: a = m
                elif v > Thi: b = m
                else: out.append(m); break
        return out

    def gelfand(self, direction):
        """constants (theta, C, t, Kb) with theta < rho such that ||M^m v||_inf <= Kb C theta^m ||v without coord t||_inf
        for all m >= 0 and all v with lam(v) = 0, where (M, lam) = (c, lam_+) or (c^{-1}, lam_-)."""
        if direction in self._gel: return self._gel[direction]
        R = self.R; n = self.n
        M, lam = (self.c, self.lp) if direction > 0 else (self.ci, self.lm)
        nz = [i for i in range(n) if R.sign(lam[i]) != 0]
        t = max(nz, key=lambda i: R.abs_lo(lam[i])); idx = [i for i in range(n) if i != t]
        P = 64
        while True:
            R.refine_to(P + 16); lt = R.bounds(lam[t])
            ratio = {i: iv_div(R.bounds(lam[i]), lt) for i in idx}
            A = [[(_rd(M[j][i] - max(ratio[i][0] * M[j][t], ratio[i][1] * M[j][t]), P),
                   _ru(M[j][i] - min(ratio[i][0] * M[j][t], ratio[i][1] * M[j][t]), P)) for i in idx] for j in idx]
            Kb = 1 + sum(max(abs(ratio[i][0]), abs(ratio[i][1])) for i in idx)
            rlo = R.lo(); S = A; pw = 1
            for q in range(1, 6 + P // 32):
                S = ivmat_mul(S, S, P); pw *= 2
                N = ivmat_norm(S)
                theta = max(Fraction(iroot_ceil(ceil(N * (1 << (P * pw))), pw), 1 << P), Fraction(1, 1 << P))
                if theta < rlo:
                    C = Fraction(1); Ab = [[(Fraction(int(i == j)),) * 2 for j in range(len(idx))] for i in range(len(idx))]
                    for e in range(1, pw):
                        Ab = ivmat_mul(Ab, A, P); C = max(C, ivmat_norm(Ab) / theta ** e)
                    self._gel[direction] = (theta, C, t, Kb)
                    return self._gel[direction]
            P *= 2

    def window(self, G):
        """(m_plus, m_minus) such that the sign patterns of C_m are constant for m >= m_plus and for m <= -m_minus;
        None if some needed quantity vanishes (this never happens at a seed order)."""
        R = self.R; n = self.n
        Gi = int_inverse(G)
        if Gi is None: return None
        GiT = transpose(Gi); normGiT = max(sum(abs(x) for x in r) for r in GiT)
        out = []
        for direction in (1, -1):
            lam, y = (self.lp, self.yp) if direction > 0 else (self.lm, self.ym)
            w = [lin(GiT[i], y) for i in range(n)]
            if any(R.sign(wi) == 0 for wi in w) or any(R.sign(lam[k]) == 0 for k in range(n)): return None
            theta, C, t, Kb = self.gelfand(direction)
            den = []
            for k in range(n): den = padd(den, pmul(lam[k], y[k]))
            den_lo, den_hi = R.abs_lo(den), R.abs_hi(den)
            wmin = min(R.abs_lo(wi) for wi in w); ratio = R.lo() / theta; mdir = 0
            for k in range(n):
                alo = R.abs_lo(lam[k]) / den_hi; ahi = R.abs_hi(lam[k]) / den_lo
                Lk = alo * wmin
                rk = max(int(i == k) + ahi * R.abs_hi(y[i]) for i in range(n) if i != t)
                Uk = normGiT * Kb * C * rk; m = 0; val = Lk
                while val <= Uk: val *= ratio; m += 1
                mdir = max(mdir, m)
            out.append(mdir)
        return tuple(out)


# ======================================================================================================================
# descent, walk, certificate
# ======================================================================================================================

def st_ok(U, eps):
    """Speyer-Thomas conditions in companion form: same sign a<b: U_ab <= 0; negative before positive: U_ab = 0."""
    n = len(U)
    if any(e == 0 for e in eps): return False
    for a in range(n):
        for b in range(a + 1, n):
            if eps[a] == eps[b] and U[a][b] > 0: return False
            if eps[a] == -1 and eps[b] == 1 and U[a][b] != 0: return False
    return True

def descent(od, s, N_cap, E_cap):
    """exact greedy height descent towards s lam_+ + lam_-/s. -> (kind, Gamma rows), kind in obtuse, stuck, zero, cap."""
    g = descent_gen(od, s, N_cap, E_cap, None)
    while True:
        try: next(g)
        except StopIteration as e: return e.value

def descent_gen(od, s, N_cap, E_cap, chunk):
    """generator form of descent(): yields after every `chunk` steps (never if chunk is None) and returns (kind, G)."""
    R = od.R; n = od.n; S = sym(od.U); a, b = s.numerator, s.denominator
    Phi = [R.reduce(padd(pscale(od.lp[k], a * a), pscale(od.lm[k], b * b))) for k in range(n)]
    G = identity(n); Hs = [Phi[i] for i in range(n)]; sg = [1] * n
    for i in range(n):
        si = R.sign(Hs[i])
        if si == 0: return 'zero', G
        if si < 0: G[i] = [-x for x in G[i]]; Hs[i] = pscale(Hs[i], -1); sg[i] = -1
    Gs = [[sg[i] * sg[j] * S[i][j] for j in range(n)] for i in range(n)]
    steps = 0
    while steps < N_cap:
        cands = []
        for i in range(n):
            for j in range(n):
                al = Gs[i][j]
                if i != j and al > 0 and R.sign(psub(pscale(Hs[i], 2), pscale(Hs[j], al))) > 0:
                    x = pscale(Hs[j], al); y = psub(pscale(Hs[i], 2), x)
                    cands.append((i, j, al, x if R.sign(psub(y, x)) >= 0 else y))
        if not cands:
            acute = any(Gs[i][j] > 0 for i in range(n) for j in range(i + 1, n))
            return ('stuck' if acute else 'obtuse'), G
        best = cands[0]
        for cnd in cands[1:]:
            if R.sign(psub(cnd[3], best[3])) > 0: best = cnd
        i, j, al, _ = best
        v = [G[i][k] - al * G[j][k] for k in range(n)]; hv = psub(Hs[i], pscale(Hs[j], al)); e = 1
        sv = R.sign(hv)
        if sv == 0: return 'zero', G
        if sv < 0: v = [-x for x in v]; hv = pscale(hv, -1); e = -1
        G[i] = v; Hs[i] = hv
        for k in range(n):
            if k != i: Gs[i][k] = e * (Gs[i][k] - al * Gs[j][k]); Gs[k][i] = Gs[i][k]
        steps += 1
        if max(abs(x) for x in v) > E_cap: return 'cap', G
        if chunk and steps % chunk == 0: yield steps
    return 'cap', G

def gram(U, G):
    return mat_mul(mat_mul(G, U), transpose(G))

def tri_order(Gm):
    n = len(Gm); rem = set(range(n)); order = []
    if any(Gm[i][i] != 1 for i in range(n)): return None
    while rem:
        cand = [v for v in rem if all(Gm[x][v] == 0 for x in rem if x != v)]
        if not cand: return None
        v = min(cand); order.append(v); rem.discard(v)
    return order

def acyclic_from_gamma(U, G):
    n = len(U); Gm = gram(U, G); pi = tri_order(Gm)
    if pi is None: return None
    B0 = [[0] * n for _ in range(n)]
    for x in range(n):
        for y in range(x + 1, n):
            w = -Gm[pi[x]][pi[y]]
            if w < 0: return None
            B0[x][y] = w; B0[y][x] = -w
    return B0, pi

def reflect_basis(U, G, i):
    n = len(U); S = sym(U); gi = G[i]
    Sgi = [sum(gi[a] * S[a][b] for a in range(n)) for b in range(n)]; out = []
    for j, gj in enumerate(G):
        if j == i: out.append([-x for x in gi])
        else:
            p = sum(Sgi[b] * gj[b] for b in range(n)); out.append([gj[k] - p * gi[k] for k in range(n)])
    return out

def certify(od, G, win):
    """search m in [-m_minus, m_plus] with C_m = (Gamma-coordinates of c^m e_k)_k sign-coherent and satisfying st_ok
    (up to a global sign). -> (m, C, eps) or None."""
    Gi = int_inverse(G)
    if Gi is None: return None
    mp, mm = win
    ms = [0] + [s * m for m in range(1, max(mp, mm) + 1) for s in (1, -1) if (s > 0 and m <= mp) or (s < 0 and m <= mm)]
    for m in ms:
        C = mat_mul(transpose(od.power(m)), Gi); eps = []
        for r in C:
            if all(x >= 0 for x in r) and any(r): eps.append(1)
            elif all(x <= 0 for x in r) and any(r): eps.append(-1)
            else: eps = None; break
        if eps is None: continue
        if st_ok(od.U, eps): return m, C, eps
        neg = [-x for x in eps]
        if st_ok(od.U, neg): return m, [[-x for x in r] for r in C], neg
    return None

def package(od, G, B0, pi, ce, s):
    m, C, eps = ce; n = od.n
    V = [[C[k][pi[x]] for x in range(n)] for k in range(n)]
    return dict(kind='c-vectors', order=od.order, acyclic=B0, c_vectors=V, m=m, signs=eps, gamma=G, pi=list(pi),
                s=str(s))

def walk(od, G, s):
    """axis walk through one period, starting from the chamber of the descent; certificate test in every chamber."""
    R = od.R; n = od.n; a, b = s.numerator, s.denominator
    for _ in range(n + 1):
        aq = acyclic_from_gamma(od.U, G)
        if aq is None: return None
        B0, pi = aq
        if not is_connected(B0): return None
        win = od.window(G)
        if win is None: return None
        ce = certify(od, G, win)
        if ce: return package(od, G, B0, pi, ce, s)
        A = [lin(g, od.lp) for g in G]; Bv = [lin(g, od.lm) for g in G]; best = None
        for i in range(n):
            if R.sign(A[i]) < 0:
                # theta_i < theta_best  <=>  B_best A_i - B_i A_best < 0
                if best is None or R.sign(psub(pmul(Bv[best], A[i]), pmul(Bv[i], A[best]))) < 0: best = i
        if best is None: return None
        # end of the period: theta_best >= rho^2 s^2  <=>  b^2 B_best + a^2 rho^2 A_best >= 0
        if R.sign(padd(pscale(Bv[best], b * b), pscale([0, 0] + A[best], a * a))) >= 0: return None
        G = reflect_basis(od.U, G, best)
    return None


def extended_mutate(B, C, k):
    """mutation at k of the extended exchange matrix [B; C] (principal coefficients; C has the c-vectors as columns)."""
    n = len(B); C2 = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if j == k: C2[i][j] = -C[i][j]
            else:
                a, b = C[i][k], B[k][j]
                C2[i][j] = C[i][j] + (a * b if (a > 0 and b > 0) else (-a * b if (a < 0 and b < 0) else 0))
    return mutate(B, k), C2

def mutation_path(B, cert):
    """a mutation sequence taking B to an acyclic quiver, recovered from a c-vector certificate.

    The certificate gives the extended exchange matrix [B; C] of a seed of the cluster algebra of the acyclic quiver
    cert['acyclic'] (column sigma_a of C is the c-vector V[a]). Best-first search on sum |C_ij| through genuine seeds
    terminates: a C-matrix determines its seed, so only finitely many seeds have sum |C_ij| below any bound, and the
    initial seed (C = I, acyclic quiver) is reachable. -> (path, acyclic quiver reached)."""
    import heapq
    n = len(B); sigma = cert['order']; V = cert['c_vectors']
    C = [[0] * n for _ in range(n)]
    for a in range(n):
        for i in range(n): C[i][sigma[a]] = V[a][i]
    key = lambda X, Y: (tuple(map(tuple, X)), tuple(map(tuple, Y)))
    norm = lambda Y: sum(abs(x) for r in Y for x in r)
    heap = [(norm(C), 0, 0, B, C, None)]; seen = {key(B, C)}; cnt = 0   # paths as linked lists (k, parent)
    while heap:
        f, d, _, Bc, Cc, node = heapq.heappop(heap)
        if is_acyclic(Bc):
            path = []
            while node: path.append(node[0]); node = node[1]
            return path[::-1], Bc
        for k in range(n):
            B2, C2 = extended_mutate(Bc, Cc, k); kk = key(B2, C2)
            if kk in seen: continue
            seen.add(kk); cnt += 1
            heapq.heappush(heap, (norm(C2), d + 1, cnt, B2, C2, (k, node)))
    raise RuntimeError('no acyclic quiver reached; the certificate is not valid')


# ======================================================================================================================
# independent certificate check
# ======================================================================================================================

def is_real_root(v, S0):
    n = len(v); v = list(v)
    if not any(v): return False
    if all(x <= 0 for x in v): v = [-x for x in v]
    if not all(x >= 0 for x in v): return False
    if sum(v[i] * S0[i][j] * v[j] for i in range(n) for j in range(n)) != 2: return False
    while sum(v) > 1:
        for i in range(n):
            a = sum(S0[i][j] * v[j] for j in range(n))
            if a > 0:
                v[i] -= a
                if v[i] < 0: return False
                break
        else:
            return False
    return True

def _refl_matrix(v, S0):
    n = len(v); Sv = [sum(S0[i][j] * v[j] for j in range(n)) for i in range(n)]
    return [[int(i == j) - v[i] * Sv[j] for j in range(n)] for i in range(n)]

def verify_certificate(B, cert):
    """exact check of a certificate, independent of the search. -> (ok, message)."""
    n = len(B); kind = cert.get('kind')
    if kind == 'acyclic-input':
        return (is_acyclic(B), 'input is acyclic' if is_acyclic(B) else 'input is not acyclic')
    if kind == 'mutation-path':
        X = [list(r) for r in B]
        for k in cert['path']: X = mutate(X, k)
        ok = is_acyclic(X) and X == cert['acyclic']
        return (ok, 'mutation sequence ends at an acyclic quiver' if ok else 'mutation sequence check FAILED')
    if kind != 'c-vectors': return (False, 'unknown certificate kind')
    sigma, B0, V = list(cert['order']), cert['acyclic'], cert['c_vectors']
    if sorted(sigma) != list(range(n)): return (False, 'order is not a permutation')
    try: check_skew(B0)
    except ValueError as e: return (False, 'acyclic quiver: ' + str(e))
    if any(B0[i][j] < 0 for i in range(n) for j in range(i + 1, n)): return (False, 'acyclic quiver not topologically labelled')
    U0 = companion(B0, list(range(n))); S0 = sym(U0); signs = []
    for v in V:
        if all(x >= 0 for x in v) and any(v): signs.append(1)
        elif all(x <= 0 for x in v) and any(v): signs.append(-1)
        else: return (False, 'a c-vector is not sign-coherent')
        if not is_real_root(v, S0): return (False, 'a c-vector is not a real root')
    if abs(frac_det(V)) != 1: return (False, 'c-vectors are not a unimodular basis')
    def chi(x, y): return sum(x[i] * U0[i][j] * y[j] for i in range(n) for j in range(n))
    def sform(x, y): return sum(x[i] * S0[i][j] * y[j] for i in range(n) for j in range(n))
    for a in range(n):
        for b in range(a + 1, n):
            if signs[a] == signs[b] and sform(V[a], V[b]) > 0: return (False, 'ST condition (2) fails')
    order = [k for k in range(n) if signs[k] == 1] + [k for k in range(n) if signs[k] == -1]
    P = identity(n)
    for k in order: P = mat_mul(P, _refl_matrix(V[k], S0))
    E = identity(n)
    for i in range(n): E = mat_mul(E, _refl_matrix([int(j == i) for j in range(n)], S0))
    if P != E: return (False, 'ST condition (3) fails')
    for a in range(n):
        for b in range(n):
            if chi(V[b], V[a]) - chi(V[a], V[b]) != B[sigma[a]][sigma[b]]: return (False, 'exchange matrix mismatch')
    if 'path' in cert:
        X = [list(r) for r in B]
        for k in cert['path']: X = mutate(X, k)
        if not (is_acyclic(X) and X == cert['path_end']): return (False, 'mutation sequence check FAILED')
    return (True, 'c-vectors of a seed of the acyclic quiver with exchange matrix B (Speyer-Thomas Thm 1.4 + Thm 7.2)')


# ======================================================================================================================
# finite type, caps, main entry points
# ======================================================================================================================

def canonical_form(B):
    """a canonical form of the quiver B under relabelling: colour refinement (by colours and arrow weights of the
    neighbours) plus individualization of the first non-singleton cell, minimised over the branches (a small
    version of the method of nauty). Equal for isomorphic quivers, distinct otherwise."""
    n = len(B)
    def refine(col):
        while True:
            sig = [(col[v], tuple(sorted((col[w], B[v][w]) for w in range(n) if B[v][w]))) for v in range(n)]
            rank = {x: i for i, x in enumerate(sorted(set(sig)))}
            new = [rank[x] for x in sig]
            if len(set(new)) == len(set(col)): return new
            col = new
    best = [None]
    def search(col):
        col = refine(col)
        if len(set(col)) == n:
            order = sorted(range(n), key=lambda v: col[v])
            t = tuple(B[order[i]][order[j]] for i in range(n) for j in range(i + 1, n))
            if best[0] is None or t < best[0]: best[0] = t
            return
        c = min(x for x in set(col) if col.count(x) > 1)
        for v in [v for v in range(n) if col[v] == c]:
            search([2 * x + (1 if (x > c or (x == c and w != v)) else 0) for w, x in enumerate(col)])
    search([0] * n)
    return best[0]

def finite_search(B):
    """breadth-first search, up to isomorphism, over the quivers with all |b_ij| <= 2 that are mutation equivalent
    to B through such quivers (a finite set). -> (path, acyclic quiver) or None. Complete for finite mutation type
    (FST): acyclicity is invariant under relabelling, and mutations of isomorphic quivers are isomorphic."""
    n = len(B)
    seen = {canonical_form(B)}; dq = deque([(B, [])])
    while dq:
        X, path = dq.popleft()
        if is_acyclic(X): return path, X
        for k in range(n):
            Y = mutate(X, k)
            if max(abs(x) for r in Y for x in r) > 2: continue
            ky = canonical_form(Y)
            if ky not in seen: seen.add(ky); dq.append((Y, path + [k]))
    return None

def uniform_caps(n, beta):
    """integer upper bounds for N_* and E_* (write-up, Lemma 'Uniform caps')."""
    A = 1 + beta; Lam = n * A ** n; X1 = factorial(n - 1) * (2 * Lam) ** (n - 1)
    AQ = 2 * (isqrt(Lam) + 1); LamQ = n * AQ ** n; X2 = factorial(n - 1) * (2 * LamQ) ** (n - 1)
    X3 = n * AQ * X2; X4 = n * n * AQ * X2 ** 2
    inv_xi = (n * n * A ** (n - 1) * X1 ** 2) ** (n - 1); inv_nu = X3 ** (2 * (n - 1)) * X4
    inv_delta = 2 * (2 * n + 1) * (Lam + 1) ** n; H = 2 * Lam * X1
    R = H * inv_delta * (isqrt(inv_xi * inv_nu) + 1)
    return n * (1 + R) ** n, factorial(n) * R ** n


# ======================================================================================================================
# Theorem P orders and rigorous NO filters (writeup Section 7, Corollary 7.4)
# ======================================================================================================================

def chordless_cycles(B):
    """chordless cycles (length >= 3) of the underlying simple graph, each as a vertex list in traversal order."""
    n = len(B); out = []
    for k in range(3, n + 1):
        for S in itertools.combinations(range(n), k):
            if any(sum(1 for b in S if b != a and B[a][b]) != 2 for a in S): continue
            cyc = [S[0]]; prev = None
            while len(cyc) < k:
                nxt = [b for b in S if B[cyc[-1]][b] and b != prev and b not in cyc]
                if not nxt: break
                prev = cyc[-1]; cyc.append(nxt[0])
            if len(cyc) == k and B[cyc[-1]][cyc[0]]: out.append(cyc)
    return out

def in_lambda(B, order, cycles=None):
    """order in Lambda(B): every chordless cycle has winding number 1 (oriented, traversed along its arrows) or 0."""
    pos = {v: i for i, v in enumerate(order)}
    for cyc in (chordless_cycles(B) if cycles is None else cycles):
        k = len(cyc); edges = [(cyc[i], cyc[(i + 1) % k]) for i in range(k)]
        w = sum(1 for a, b in edges if B[a][b] > 0 and pos[a] > pos[b]) - sum(1 for a, b in edges if B[a][b] < 0 and pos[a] < pos[b])
        fwd = all(B[a][b] > 0 for a, b in edges); bwd = all(B[a][b] < 0 for a, b in edges)
        if w != (1 if fwd else -1 if bwd else 0): return False
    return True

def _orientation_key(B, lam):
    n = len(B); pos = {v: i for i, v in enumerate(lam)}
    return tuple(sorted((v, w) for v in range(n) for w in range(n) if B[v][w] and pos[v] < pos[w]))

def _lambda_element(B, cycles):
    """one order in Lambda(B), or None: insert vertices one at a time into a cyclic order, pruning as soon as a
    chordless cycle with all its vertices placed has the wrong winding number (it depends only on their cyclic order)."""
    n = len(B); order = []; seen = set(); queue = [0]
    while len(order) < n:                                   # BFS order, so that cycles close early
        if not queue: queue = [min(v for v in range(n) if v not in seen)]
        v = queue.pop(0)
        if v in seen: continue
        seen.add(v); order.append(v); queue += [w for w in range(n) if B[v][w] and w not in seen]
    closes = {k: [c for c in cycles if order[k] in c and all(order.index(x) <= k for x in c)] for k in range(n)}
    def rec(k, cyc):
        if k == n: return cyc
        v = order[k]
        for pos in range(1, len(cyc) + 1):
            c2 = cyc[:pos] + [v] + cyc[pos:]
            if all(in_lambda(B, [x for x in c2 if x in c], [c]) for c in closes[k]):
                r = rec(k + 1, c2)
                if r: return r
        return None
    return rec(1, [order[0]])

def lambda_classes(B, brute_force_max=8):
    """one linear order from each class of Lambda(B) under exchanges of adjacent vertices not joined by an arrow
    (a class = the acyclic orientation the order induces). Empty iff B has no totally proper cyclic ordering.
    n <= brute_force_max: enumerate all (n-1)! cyclic orders. Larger n: find one element by pruned insertion, then
    generate the rest by source-to-sink flips; this is complete because acyclic orientations with the same
    circulation around every cycle are connected by such flips (Pretzel 1986), and the winding numbers fix the
    circulations."""
    n = len(B); cycles = chordless_cycles(B)
    if n <= brute_force_max:
        seen = {}
        for rest in itertools.permutations(range(1, n)):
            o = (0,) + rest
            if not in_lambda(B, o, cycles): continue
            for r in range(n):
                lam = o[r:] + o[:r]; seen.setdefault(_orientation_key(B, lam), lam)
        return sorted(seen.values())
    lam0 = _lambda_element(B, cycles)
    if lam0 is None: return []
    lam0 = tuple(lam0); seen = {_orientation_key(B, lam0): lam0}; stack = [lam0]
    while stack:
        lam = stack.pop(); pos = {v: i for i, v in enumerate(lam)}
        for x in lam:                                       # x a source of the orientation: no neighbour before it
            if all(pos[w] > pos[x] for w in range(n) if B[x][w]):
                rest = [v for v in lam if v != x]; new = tuple(rest + [x]); key = _orientation_key(B, new)
                if key not in seen: seen[key] = new; stack.append(new)
    return sorted(seen.values())

def bbh_mutation_cyclic(B3):
    """3-vertex quiver mutation-cyclic? (Beineke-Bruestle-Hille: cyclic, all weights >= 2, Markov constant <= 4)."""
    x, y, z = B3[0][1], B3[1][2], B3[2][0]
    if not ((x > 0 and y > 0 and z > 0) or (x < 0 and y < 0 and z < 0)): return False
    x, y, z = abs(x), abs(y), abs(z)
    return min(x, y, z) >= 2 and x * x + y * y + z * z - x * y * z <= 4

def subquiver_filter(B, sizes=(3,)):
    """a full subquiver that is not mutation-acyclic (then neither is B, by [BMR]); -> (vertices, how) or None.
    Size 3 uses the Beineke-Bruestle-Hille criterion; larger sizes use decide() recursively."""
    n = len(B)
    for k in sizes:
        if k >= n: continue
        for S in itertools.combinations(range(n), k):
            Bs = [[B[i][j] for j in S] for i in S]
            if k == 3:
                if bbh_mutation_cyclic(Bs): return S, 'Markov triangle (BBH)'
            elif is_connected(Bs) and not is_acyclic(Bs):
                if decide(Bs, orders='auto', verify=False).answer == 'NO': return S, 'decided NO'
    return None

def _acyclic_on(B, verts):
    verts = list(verts); rem = set(verts)
    while rem:
        src = [v for v in rem if all(B[w][v] <= 0 for w in rem)]
        if not src: return False
        rem.discard(src[0])
    return True

def vortex_filter(B):
    """a vertex v whose in- or out-neighbourhood induces a quiver with an oriented cycle, or None. Such B is not
    mutation-acyclic [Ne, Thm 4.4] (cf. Warkentin's thesis, Rem 2.2)."""
    n = len(B)
    for v in range(n):
        ins = [a for a in range(n) if B[a][v] > 0]; outs = [b for b in range(n) if B[v][b] > 0]
        if not _acyclic_on(B, ins) or not _acyclic_on(B, outs): return v
    return None

def fork_point(B):
    """the point of return r if B is a fork in Warkentin's sense (Def 2.1 of his thesis), else None."""
    n = len(B)
    if any(abs(B[i][j]) < 2 for i in range(n) for j in range(n) if i != j): return None
    for r in range(n):
        ins = [i for i in range(n) if B[i][r] > 0]; outs = [j for j in range(n) if B[r][j] > 0]
        if ins and outs and all(B[j][i] > B[i][r] and B[j][i] > B[r][j] for i in ins for j in outs) \
                and _acyclic_on(B, ins) and _acyclic_on(B, outs):
            return r
    return None

def combinatorial_yes(B, budget=400):
    """YES fast path (docs/moonshots/forks): unfork by mutating at points of return, then a best-first search through
    non-forks with max|b| at most that of the unforked quiver. -> (path, acyclic quiver) or None (inconclusive).
    Any path found is an explicit certificate, so this never affects correctness."""
    import heapq
    path = []; X = B; cap = sum(abs(x) for r in B for x in r) + 10
    while len(path) < cap:
        r = fork_point(X)
        if r is None: break
        X2 = mutate(X, r)
        if fork_point(X2) == r: return None                  # a centre: every quiver in the class is a fork
        X = X2; path.append(r)
    m = max(abs(x) for r in X for x in r); n = len(B)
    key = lambda Y: tuple(map(tuple, Y)); seen = {key(X)}
    heap = [(sum(abs(x) for r in X for x in r), 0, X, [])]; cnt = 0
    while heap and cnt < budget:
        _, _, Y, p = heapq.heappop(heap); cnt += 1
        if is_acyclic(Y): return path + p, Y
        for k in range(n):
            Z = mutate(Y, k)
            if key(Z) in seen or max(abs(x) for r in Z for x in r) > m or fork_point(Z) is not None: continue
            seen.add(key(Z)); heapq.heappush(heap, (sum(abs(x) for r in Z for x in r), cnt * n + k + 1, Z, p + [k]))
    return None

def _det_int(A):
    A = [r[:] for r in A]; n = len(A); sgn = 1; prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            for i in range(k + 1, n):
                if A[i][k]: A[k], A[i] = A[i], A[k]; sgn = -sgn; break
            else: return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n): A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sgn * A[n - 1][n - 1]

def coxeter_candidates(f, node_budget=300000):
    """connected acyclic quivers with Coxeter polynomial f (Lemma candidate), by branch and bound on Neville's
    formula M_Q = n - a_1 = sum_{i<j} b_ij P_ij (P = (I - N)^-1, topological labels). -> list, or None if the
    node budget runs out (then the filter is inconclusive)."""
    n = len(f) - 1; Mval = n - f[n - 1]; pts = [1, -1, 2, -2, 3]
    vals = [sum(c * x ** i for i, c in enumerate(f)) for x in pts]
    pairs = [(i, j) for j in range(1, n) for i in range(j - 1, -1, -1)]
    b = [[0] * n for _ in range(n)]; P = [[int(i == j) for j in range(n)] for i in range(n)]; out = []; nodes = [0]
    def test():
        Bq = [[(b[i][j] if i < j else -b[j][i]) if i != j else 0 for j in range(n)] for i in range(n)]
        if not is_connected(Bq): return False
        U = companion(Bq, list(range(n)))
        if any(_det_int([[x * U[i][j] + U[j][i] for j in range(n)] for i in range(n)]) != v for x, v in zip(pts, vals)): return False
        return fl_adjugate(coxeter(U))[0] == list(f)
    def rec(idx, msum):
        nodes[0] += 1
        if nodes[0] > node_budget: raise OverflowError
        if idx == len(pairs):
            if msum == Mval and test(): out.append(tuple(b[i][j] for i in range(n) for j in range(i + 1, n)))
            return
        i, j = pairs[idx]; base = sum(P[i][k] * b[k][j] for k in range(i + 1, j)); w = 0
        while msum + w * (w + base) <= Mval:
            b[i][j] = w; P[i][j] = w + base; rec(idx + 1, msum + w * (w + base)); w += 1
        b[i][j] = 0; P[i][j] = 0
    try: rec(0, 0)
    except OverflowError: return None
    return out

def g_set_nonempty(od):
    """G(sigma) != empty set, where G(sigma) = {theta > 0 : eps(theta) has no zero and StOk(U, +-eps(theta))} and
    eps_k(theta) = sgn(theta lam_+(e_k) + lam_-(e_k)). By Theorem W(a) of docs/moonshots/window (audited in
    docs/moonshots/audit), Certify succeeds in a chamber reached by moves, obtuse and triangular, with axis value
    theta, at exponent m iff theta rho^(2m) is in G(sigma). So an order with G(sigma) empty never certifies."""
    R, n, U, lp, lm = od.R, od.n, od.U, od.lp, od.lm
    sp = [R.sign(x) for x in lp]; sm = [R.sign(x) for x in lm]
    if 0 in sp or 0 in sm: return False
    pos = [k for k in range(n) if sp[k] != sm[k]]          # breakpoints theta_k = -lam_-(e_k)/lam_+(e_k) > 0
    def cmp(a, b):                                          # sign(theta_a - theta_b)
        return R.sign(R.reduce(psub(pmul(lm[b], lp[a]), pmul(lm[a], lp[b])))) * sp[a] * sp[b]
    pos.sort(key=cmp_to_key(cmp))
    groups = []
    for k in pos:
        if groups and cmp(groups[-1][0], k) == 0: groups[-1].append(k)
        else: groups.append([k])
    below = set()                                           # breakpoints below theta
    for i in range(len(groups) + 1):
        if i: below.update(groups[i - 1])
        eps = [sp[k] if (k not in pos or k in below) else -sp[k] for k in range(n)]
        if st_ok(U, eps) or st_ok(U, [-e for e in eps]): return True
    return False

def _order_task(od, s, N_cap, E_cap, chunk):
    """descent at (order, s) in chunks, then the axis walk. Returns ('cert', cert) | ('bad', why) | ('cap', None).
    'bad' outcomes cannot occur at a seed order for generic s (Lemma nostuck, Prop descent, Cor slicechamber, proofs
    of Theorems B' and D), and at most n values of s^2 are non-generic (Lemma transport(c))."""
    kind, G = yield from descent_gen(od, s, N_cap, E_cap, chunk)
    if kind == 'cap': return 'cap', None
    if kind != 'obtuse': return 'bad', kind
    cert = walk(od, G, s)
    return ('cert', cert) if cert else ('bad', 'walk')

# ======================================================================================================================
# polynomial-time selection of the class (SELECT; writeup Section 7, Theorems 7.x; docs/moonshots/select, audit2)
# ======================================================================================================================

def chordless_cycle_basis(B):
    """a basis of the cycle space over GF(2) consisting of chordless cycles (B connected): the fundamental cycles of a
    BFS tree, each repeatedly replaced by a strictly shorter chordless half that keeps the family independent."""
    n = len(B); par = {0: None}; order = [0]; q = deque([0])
    while q:
        x = q.popleft()
        for y in range(n):
            if B[x][y] and y not in par: par[y] = x; q.append(y); order.append(y)
    depth = {0: 0}
    for v in order[1:]: depth[v] = depth[par[v]] + 1
    def tree_path(a, b):
        pa, pb = [a], [b]
        while pa[-1] != pb[-1]:
            if depth[pa[-1]] >= depth[pb[-1]]: pa.append(par[pa[-1]])
            else: pb.append(par[pb[-1]])
        return pa + pb[-2::-1]
    tree = {frozenset((v, par[v])) for v in par if par[v] is not None}
    edges = [frozenset((a, b)) for a in range(n) for b in range(a + 1, n) if B[a][b]]
    eidx = {e: i for i, e in enumerate(edges)}
    def vec(cyc):
        v = 0
        for i in range(len(cyc)): v ^= 1 << eidx[frozenset((cyc[i], cyc[(i + 1) % len(cyc)]))]
        return v
    def independent(vs):
        piv = {}
        for r in vs:
            for p in sorted(piv, reverse=True):
                if r >> p & 1: r ^= piv[p]
            if r == 0: return False
            piv[r.bit_length() - 1] = r
        return True
    fam = [tree_path(*sorted(e)) for e in edges if e not in tree]; vecs = [vec(c) for c in fam]
    for idx in range(len(fam)):
        while True:
            cyc = fam[idx]; k = len(cyc); chord = None
            for i in range(k):
                for j in range(i + 2, k):
                    if (i, j) != (0, k - 1) and B[cyc[i]][cyc[j]]: chord = (i, j); break
                if chord: break
            if not chord: break
            i, j = chord; h1 = cyc[i:j + 1]; h2 = cyc[j:] + cyc[:i + 1]
            v1 = vecs[:idx] + [vec(h1)] + vecs[idx + 1:]
            if independent(v1): fam[idx] = h1; vecs = v1
            else: fam[idx] = h2; vecs[idx] = vec(h2)
    return fam

def winding_order(B):
    """a linear order whose closure has winding number 1 on every oriented and 0 on every non-oriented chordless cycle,
    found in polynomial time (audit2 fix 5; the linear program of [FN, Thm 2.16] as difference constraints), B connected.
    -> order, or None, which proves Lambda(B) empty. If Lambda(B) is not empty, the order lies in Lambda(B).
    Method: winding numbers are additive on H_1 [FN, Obs. 2.13], and the wrap cochain delta(u->v) = [u after v] of an
    order is determined up to coboundaries by them. Solve over Q for an integer cochain k (zero on a BFS tree) with
    the target windings on a chordless GF(2)-basis (its matrix in fundamental-cycle coordinates has odd determinant);
    a non-integral k means Lambda(B) is empty. Then find integers Y with 1 <= Y_v - Y_u + N k_e <= N - 1 for every
    arrow e = u->v (N = n + 1) by Bellman-Ford, and sort the vertices by Y mod N."""
    n = len(B); par = {0: None}; q = deque([0])
    while q:
        x = q.popleft()
        for y in range(n):
            if B[x][y] and y not in par: par[y] = x; q.append(y)
    arrows = [(u, v) for u in range(n) for v in range(n) if B[u][v] > 0]
    col = {}
    for u, v in arrows:
        if par.get(v) != u and par.get(u) != v: col[(u, v)] = len(col)
    m = len(col); rows = []
    for cyc in chordless_cycle_basis(B):
        k = len(cyc); r = [Fraction(0)] * (m + 1)
        steps = [(cyc[i], cyc[(i + 1) % k]) for i in range(k)]
        for a, b in steps:
            if B[a][b] > 0 and (a, b) in col: r[col[(a, b)]] += 1
            elif B[a][b] < 0 and (b, a) in col: r[col[(b, a)]] -= 1
        r[m] = Fraction(1 if all(B[a][b] > 0 for a, b in steps) else -1 if all(B[a][b] < 0 for a, b in steps) else 0)
        rows.append(r)
    for c in range(m):                                      # Gauss-Jordan over Q (the matrix is invertible)
        p = next(i for i in range(c, m) if rows[i][c] != 0)
        rows[c], rows[p] = rows[p], rows[c]; piv = rows[c][c]; rows[c] = [x / piv for x in rows[c]]
        for i in range(m):
            if i != c and rows[i][c] != 0: f = rows[i][c]; rows[i] = [x - f * y for x, y in zip(rows[i], rows[c])]
    kc = [rows[c][m] for c in range(m)]
    if any(x.denominator != 1 for x in kc): return None
    N = n + 1; cons = []                                    # (u, v, w): Y_v <= Y_u + w
    for u, v in arrows:
        ke = int(kc[col[(u, v)]]) if (u, v) in col else 0
        cons.append((u, v, N * (1 - ke) - 1)); cons.append((v, u, N * ke - 1))
    Y = [0] * n
    for it in range(n + 1):
        changed = False
        for u, v, w in cons:
            if Y[u] + w < Y[v]: Y[v] = Y[u] + w; changed = True
        if not changed: break
        if it == n: return None                             # a negative cycle: no order has these windings
    return tuple(sorted(range(n), key=lambda v: (Y[v] % N, v)))

def orientation(B, order):
    """the acyclic orientation (set of arrows x -> y of the underlying graph) induced by a linear order."""
    n = len(B); pos = {v: i for i, v in enumerate(order)}
    return frozenset((x, y) for x in range(n) for y in range(n) if B[x][y] and pos[x] < pos[y])

def linear_extension(n, O):
    """the lexicographically smallest linear order inducing the acyclic orientation O, or None if O has a cycle."""
    import heapq
    indeg = [0] * n; out = [[] for _ in range(n)]
    for a, b in O: indeg[b] += 1; out[a].append(b)
    h = [v for v in range(n) if indeg[v] == 0]; heapq.heapify(h); res = []
    while h:
        v = heapq.heappop(h); res.append(v)
        for b in out[v]:
            indeg[b] -= 1
            if indeg[b] == 0: heapq.heappush(h, b)
    return tuple(res) if len(res) == n else None

def flip_potential(B, O0, O):
    """k with k(x) - k(y) in {0, 1} on the arrows x -> y of O0 and O = O0 with the arrows where it is 1 reversed,
    i.e. O is in the source-to-sink flip class of O0 (B connected); None if there is no such k."""
    n = len(B); k = {0: 0}; st = [0]
    while st:
        x = st.pop()
        for y in range(n):
            if not B[x][y]: continue
            if (x, y) in O0: ky = k[x] - (0 if (x, y) in O else 1)
            else: ky = k[x] + (0 if (y, x) in O else 1)
            if y in k:
                if k[y] != ky: return None
            else: k[y] = ky; st.append(y)
    return tuple(k[x] for x in range(n)) if len(k) == n else None

def perron_vectors(od):
    """exact z^+ and z^- in vertex coordinates (polynomials in rho): z^{+-} = X^{-T} lam_{+-}, where X is the companion
    of the orientation of od in vertex labels; z^{+-} spans ker(X + rho^{+-1} X^T)."""
    n = od.n; UiT = transpose(inv_unitri(od.U)); out = []
    for lam in (od.lp, od.lm):
        z = [None] * n
        for a in range(n): z[od.order[a]] = od.R.reduce(lin(UiT[a], lam))
        out.append(z)
    return out

def sign_test(od, lam):
    """the lam sign test at od: StOk(U, +-sgn lam(e_k)), sgn lam without zeros."""
    sg = [od.R.sign(p) for p in lam]
    return 0 not in sg and (st_ok(od.U, sg) or st_ok(od.U, [-x for x in sg]))

def certify_tail(od, G, m_max=400):
    """certify at od in the obtuse slice chamber G with the least m >= 0 that works. By Lemma gset, Certify succeeds at
    m iff theta rho^(2m) lies in G(sigma), whose tail lies in G(sigma) at the selected class (Lemma certexists); the
    m needed is at most a few periods. -> (m, C, eps) or None."""
    Gi = int_inverse(G)
    if Gi is None: return None
    for m in range(m_max + 1):
        C = mat_mul(transpose(od.power(m)), Gi); eps = []
        for r in C:
            if all(x >= 0 for x in r) and any(r): eps.append(1)
            elif all(x <= 0 for x in r) and any(r): eps.append(-1)
            else: eps = None; break
        if eps is None: continue
        if st_ok(od.U, eps): return m, C, eps
        neg = [-x for x in eps]
        if st_ok(od.U, neg): return m, [[-x for x in r] for r in C], neg
    return None

def late_filters(B, f):
    """the expensive NO filters, run once a decision takes long: mutation-cyclic 4-vertex full subquivers (n >= 5)
    and Coxeter-polynomial candidates (n <= 5). -> reason or None."""
    n = len(B)
    if n >= 5:
        sub = subquiver_filter(B, (4,))
        if sub: return 'full subquiver on %s is not mutation-acyclic (%s; [BMR])' % (list(sub[0]), sub[1])
    if n <= 5 and coxeter_candidates(f) == []:
        return 'no connected acyclic quiver has the Coxeter polynomial of Lambda(B) (Lemma candidate)'
    return None

def _select(B, done, stats, N_cap, E_cap, chunk, late_filters_after):
    """SELECT: one order of Lambda(B) in polynomial time, the Perron rule for the classes O^+ and O^- (Theorem 1),
    then descents at O^+ only. -> Result, or None if inconclusive (a certificate search that should never fail, or the
    caps); the caller then falls back to the class search. NO answers rest on Corollary cor:Lambda, Theorem 1 (with
    Lemma D), (H5), Corollary R2, and R1' (classes Thm 3(ii); uses Theorem M); YES answers are certified."""
    n = len(B); beta = max(abs(x) for r in B for x in r)
    lam0 = winding_order(B)
    if lam0 is None: return done('NO', 'Lambda(B) is empty: no totally proper cyclic ordering (Theorem P, [Ne, FN])')
    O0 = orientation(B, lam0)
    od0 = ExactOrder(B, linear_extension(n, O0), dominance=False)
    if od0.type == 'none': return done('NO', 'the Coxeter matrix of Lambda(B) has no suitable real eigenvalue > 1 (H5)')
    if od0.type == 'unit':
        if beta > 2: return done('NO', 'the Coxeter polynomial of Lambda(B) is cyclotomic but some |b_ij| > 2 (finite mutation type)')
        fs = finite_search(B)
        if fs:
            return done('YES', 'finite mutation class with an acyclic quiver', dict(kind='mutation-path', path=fs[0], acyclic=fs[1]))
        return done('NO', 'the Coxeter polynomial of Lambda(B) is cyclotomic and the finite mutation class has no acyclic quiver')
    sel = {}
    for tag, z, lamsel in (('+', 0, lambda od: od.lp), ('-', 1, lambda od: od.lm)):
        s = [od0.R.sign(p) for p in perron_vectors(od0)[z]]
        if 0 in s: return done('NO', 'Perron rule %s: z has a zero coordinate (Theorem 1)' % tag)
        O = frozenset(((x, y) if s[x] == s[y] else (y, x)) for (x, y) in O0)
        if flip_potential(B, O0, O) is None: return done('NO', 'Perron rule %s: the orientation is not in the flip class (Theorem 1)' % tag)
        od = ExactOrder(B, linear_extension(n, O), dominance=False)   # 'wild' like od0 (congruent companions in a
        # flip class [FN, Props 4.4-4.5] give the same Coxeter polynomial and the same relative sign)
        if not sign_test(od, lamsel(od)): return done('NO', 'Perron rule %s: the selected class fails its sign test (Theorem 1)' % tag)
        sel[tag] = od
    od = sel['+']
    tasks = [(s, descent_gen(od, s, N_cap, E_cap, chunk)) for s in od.grid()]; stuckzero = 0; late_done = False
    while tasks:
        nxt = []
        for s, g in tasks:
            try:
                next(g); stats['steps'] += chunk; nxt.append((s, g))
            except StopIteration as e:
                kind, G = e.value; stats['tasks'] += 1
                if kind in ('stuck', 'zero'):
                    stuckzero += 1
                    if stuckzero == n + 1: return done('NO', 'n+1 values of s end stuck or at a zero height at the selected order %s (Corollary R2)' % (od.order,))
                elif kind == 'obtuse':
                    aq = acyclic_from_gamma(od.U, G)
                    if aq is None or not is_connected(aq[0]):
                        return done('NO', "an obtuse chamber at the selected order %s is not a connected slice chamber (R1')" % (od.order,))
                    ce = certify_tail(od, G)
                    if ce is None: return None                   # never happens (Lemma certexists); fall back
                    cert = package(od, G, aq[0], aq[1], ce, s)
                    cert['path'], cert['path_end'] = mutation_path(B, cert)
                    return done('YES', 'certificate at the selected order %s, s = %s, m = %d' % (od.order, s, ce[0]), cert)
        tasks = nxt
        if tasks and not late_done and stats['steps'] >= late_filters_after:
            late_done = True; why = late_filters(B, od.f)
            if why: return done('NO', why)
    return None                                             # only if every descent hit the caps


def _decide_auto(B, t0, chunk=32, late_filters_after=4000):
    """filters, the combinatorial YES path, then SELECT (one class, polynomial selection). If SELECT is inconclusive
    (never observed), the Corollary 7.4 class search: one order per class of Lambda(B), interleaved descents, the n+1
    rejection rule, and rigorous NO filters. Always terminates; YES is certified, NO rests on Theorems D and P and,
    for SELECT, Theorem 1."""
    n = len(B); beta = max(abs(x) for r in B for x in r)
    stats = dict(select=1, tasks=0, steps=0)
    def done(ans, why, cert=None):
        return Result(ans, why, cert, stats=stats, seconds=time.time() - t0)
    v = vortex_filter(B)
    if v is not None: return done('NO', 'the in- or out-neighbourhood of vertex %d has an oriented cycle ([Ne, Thm 4.4])' % v)
    sub = subquiver_filter(B, (3,))
    if sub: return done('NO', 'full subquiver on %s is not mutation-acyclic (%s; [BMR])' % (list(sub[0]), sub[1]))
    fy = combinatorial_yes(B)
    if fy:
        return done('YES', 'mutation sequence to an acyclic quiver (unforking + plateau search)',
                    dict(kind='mutation-path', path=fy[0], acyclic=fy[1]))
    N_cap, E_cap = uniform_caps(n, beta)
    r = _select(B, done, stats, N_cap, E_cap, chunk, late_filters_after)
    if r is not None: return r
    stats.clear(); stats.update(select=0, classes=0, unit=0, none=0, wild=0, G_empty=0, tasks=0, rejected_orders=0, steps=0)
    cls = lambda_classes(B); stats['classes'] = len(cls)
    if not cls: return done('NO', 'Lambda(B) is empty: no totally proper cyclic ordering (Theorem P, [Ne])')
    unit = False; tasks = []; bad = {}; stuckzero = {}
    for o in cls:
        od = ExactOrder(B, o); stats[od.type] += 1
        if od.type == 'unit': unit = True
        if od.type != 'wild': continue
        if not g_set_nonempty(od): stats['G_empty'] += 1; continue      # never certifies (Theorem W(a))
        for s in od.grid():
            tasks.append((o, od, s, _order_task(od, s, N_cap, E_cap, chunk))); stats['tasks'] += 1
    late_done = False
    while tasks:
        nxt = []
        for o, od, s, g in tasks:
            if bad.get(o, 0) > n: continue                       # order already rejected (n+1 rule)
            try:
                next(g); stats['steps'] += chunk; nxt.append((o, od, s, g))
            except StopIteration as e:
                res, val = e.value
                if res == 'cert':
                    val['path'], val['path_end'] = mutation_path(B, val)
                    return done('YES', 'certificate at order %s, s = %s' % (od.order, s), val)
                if res == 'bad':
                    bad[o] = bad.get(o, 0) + 1
                    if bad[o] == n + 1: stats['rejected_orders'] += 1
                    if val in ('stuck', 'zero'):                 # one-class NO rule (writeup Corollary cor:R2)
                        stuckzero[o] = stuckzero.get(o, 0) + 1
                        if stuckzero[o] == n + 1:
                            return done('NO', 'n+1 values of s end stuck or at a zero height at order %s (Corollary R2)' % (od.order,))
        tasks = [t for t in nxt if bad.get(t[0], 0) <= n]
        if tasks and not late_done and stats['steps'] >= late_filters_after:
            late_done = True; why = late_filters(B, fl_adjugate(coxeter(companion(B, cls[0])))[0])
            if why: return done('NO', why)
    if unit and beta <= 2:
        fs = finite_search(B)
        if fs:
            return done('YES', 'finite mutation class with an acyclic quiver', dict(kind='mutation-path', path=fs[0], acyclic=fs[1]))
    return done('NO', 'no class of Lambda(B) gives a certificate (Theorem D, Corollary 7.4)')


class Result:
    def __init__(self, answer, reason, certificate=None, components=None, stats=None, seconds=None):
        self.answer, self.reason, self.certificate = answer, reason, certificate
        self.components, self.stats, self.seconds = components, stats or {}, seconds

    @property
    def acyclic(self):
        return self.certificate.get('acyclic') if self.certificate else None

    def __repr__(self):
        return 'Result(%s: %s)' % (self.answer, self.reason)

    def to_dict(self):
        d = dict(answer=self.answer, reason=self.reason, seconds=self.seconds, stats=self.stats)
        if self.certificate: d['certificate'] = dict(self.certificate)
        if self.components: d['components'] = [dict(vertices=vs, result=r.to_dict()) for vs, r in self.components]
        return d


def _decide_connected(B, orders):
    n = len(B); t0 = time.time()
    if is_acyclic(B):
        return Result('YES', 'the quiver is acyclic', dict(kind='acyclic-input', acyclic=[list(r) for r in B]),
                      seconds=time.time() - t0)
    if orders == 'auto': return _decide_auto(B, t0)
    beta = max(abs(x) for r in B for x in r)
    N_cap, E_cap = uniform_caps(n, beta)
    if orders == 'all': ords = itertools.permutations(range(n))
    elif orders == 'proper':
        ords = proper_rotations(B)
        if not ords:
            return Result('NO', 'no proper cyclic ordering (Neville)', stats=dict(proper_orders=0), seconds=time.time() - t0)
    else: ords = [tuple(o) for o in orders]
    stats = dict(orders=0, unit=0, none=0, wild=0, descents=0, obtuse=0, stuck=0, zero=0, cap=0)
    unit = False
    for o in ords:
        stats['orders'] += 1
        od = ExactOrder(B, o); stats[od.type] += 1
        if od.type == 'unit': unit = True; continue
        if od.type != 'wild': continue
        for s in od.grid():
            kind, G = descent(od, s, N_cap, E_cap); stats['descents'] += 1; stats[kind] += 1
            if kind != 'obtuse': continue
            cert = walk(od, G, s)
            if cert:
                cert['path'], cert['path_end'] = mutation_path(B, cert)
                return Result('YES', 'certificate at order %s, s = %s' % (od.order, s), cert, stats=stats,
                              seconds=time.time() - t0)
    if unit and beta <= 2:
        fs = finite_search(B)
        if fs:
            return Result('YES', 'finite mutation class with an acyclic quiver',
                          dict(kind='mutation-path', path=fs[0], acyclic=fs[1]), stats=stats, seconds=time.time() - t0)
    why = 'no order gives a certificate' if orders == 'all' else 'no certificate at the given orders (not a proof of NO)'
    return Result('NO', why, stats=stats, seconds=time.time() - t0)


def decide(B, orders='auto', verify=True):
    """Decide mutation-acyclicity of the quiver B (skew-symmetric integer matrix) exactly; always 'YES' or 'NO'.

    orders='auto' (default) gives the guaranteed decision fastest: rigorous NO filters (vortex [Ne]; mutation-cyclic
    full subquivers [BBH, BMR]), a combinatorial YES path, then SELECT: one order of Lambda(B) in polynomial time, the
    Perron rule for the single sign-passing class O^+ (writeup Theorem P, Corollary 7.4, selection theorem), and
    descents at O^+ only (NO by Corollary R2 or R1'). If SELECT were ever inconclusive, it falls back to one order per
    class of Lambda(B) with interleaved descents and the n+1 rejection rule. orders='all' tries all n!
    orders (guaranteed, slower). orders='proper' (rotations of cyclic orders in which every vertex is proper at once)
    is a heuristic: its NO answers are not proved.
    """
    global _DECIDE_DEPTH
    if _DECIDE_DEPTH == 0:                                   # caches are shared within one top-level call only:
        ExactOrder._spec_cache.clear(); ExactOrder._grid_cache.clear()   # refined intervals would slow later calls
    _DECIDE_DEPTH += 1
    try: return _decide(B, orders, verify)
    finally: _DECIDE_DEPTH -= 1

_DECIDE_DEPTH = 0

def _decide(B, orders, verify):
    B = [list(map(int, r)) for r in B]; check_skew(B); t0 = time.time()
    comps = components(B)
    if len(comps) == 1:
        r = _decide_connected(B, orders)
        if verify and r.answer == 'YES':
            ok, msg = verify_certificate(B, r.certificate); assert ok, msg
        return r
    if orders not in ('all', 'proper', 'auto'): raise ValueError('explicit orders are only supported for connected quivers')
    results = []
    for comp in comps:
        Bc = [[B[i][j] for j in comp] for i in comp]
        r = _decide_connected(Bc, orders)
        if verify and r.answer == 'YES':
            ok, msg = verify_certificate(Bc, r.certificate); assert ok, msg
        results.append((comp, r))
    ans = 'NO' if any(r.answer == 'NO' for _, r in results) else 'YES'
    return Result(ans, 'disconnected: decided componentwise', components=results, seconds=time.time() - t0)


def acyclic_classes(result):
    rs = [r for _, r in result.components] if result.components else [result]
    return sorted(reflection_class(r.acyclic) for r in rs)


def equivalent(B1, B2, **kw):
    """mutation equivalence when at least one quiver is mutation-acyclic: 'YES', 'NO', or 'BOTH_MUTATION_CYCLIC'."""
    if len(B1) != len(B2): return 'NO'
    r1, r2 = decide(B1, **kw), decide(B2, **kw)
    if r1.answer == r2.answer == 'NO': return 'BOTH_MUTATION_CYCLIC'
    if r1.answer != r2.answer: return 'NO'
    return 'YES' if acyclic_classes(r1) == acyclic_classes(r2) else 'NO'


# ======================================================================================================================
# reporting, self-test, command line
# ======================================================================================================================

def _fmt(M):
    return '\n'.join('    [' + ', '.join('%d' % x for x in r) + ']' for r in M)

def report(B, r):
    lines = ['answer : %s' % r.answer, 'reason : %s' % r.reason]
    if r.seconds is not None: lines.append('time   : %.2f s' % r.seconds)
    if r.components:
        for comp, rc in r.components:
            lines.append('component %s:' % comp)
            lines += ['  ' + l for l in report([[B[i][j] for j in comp] for i in comp], rc).split('\n')]
        return '\n'.join(lines)
    c = r.certificate
    if c:
        n = len(c['acyclic'])
        lines.append('acyclic quiver (topologically labelled), upper tuple %s:' % (upper(c['acyclic']),))
        lines.append(_fmt(c['acyclic']))
        if n <= 6: lines.append('reflection class representative: %s' % (reflection_class(c['acyclic']),))
        if c['kind'] == 'c-vectors':
            lines.append('order sigma (0-based; row a <-> vertex sigma[a]): %s,  m = %d,  s = %s' % (c['order'], c['m'], c['s']))
            lines.append('c-vectors (rows, in simple-root coordinates of the acyclic quiver):')
            lines.append(_fmt(c['c_vectors']))
            if 'path' in c:
                lines.append('mutation sequence to an acyclic quiver (0-based vertices, left to right): %s' % (c['path'],))
                lines.append('acyclic quiver reached, upper tuple %s' % (upper(c['path_end']),))
        elif c['kind'] == 'mutation-path':
            lines.append('mutation sequence (0-based vertices, applied left to right): %s' % (c['path'],))
        ok, msg = verify_certificate(B, c)
        lines.append('independent check: %s (%s)' % ('OK' if ok else 'FAILED', msg))
    return '\n'.join(lines)


def selftest(verbose=True):
    rnd = random.Random(7); fails = 0; total = 0
    def check(name, B, expect, cls=None, show=True):
        nonlocal fails, total
        total += 1; t = time.time(); r = decide(B)
        ok = r.answer == expect
        if ok and cls is not None: ok = acyclic_classes(r) == [cls]
        if not ok: fails += 1
        if show or not ok:
            print('  %-4s %-30s expect %-3s got %-3s %6.2fs' % ('ok' if ok else 'FAIL', name, expect, r.answer, time.time() - t), flush=True)
    print('Fomin-Neville pair, Markov quiver, worked example:')
    check('FN Q (1,2,-2,0,-2,2)', from_upper((1, 2, -2, 0, -2, 2)), 'NO')
    check("FN Q' (-1,2,0,0,-2,-2)", from_upper((-1, 2, 0, 0, -2, -2)), 'YES')
    check('Markov (2,-2,2)', from_upper((2, -2, 2)), 'NO')
    B0 = from_upper((2, 1, 0, 3, 1, 2)); B = B0
    for k in (1, 3, 0, 2, 1): B = mutate(B, k)
    check('mutated (0,7,-110,-5,79,-379)', B, 'YES', reflection_class(B0))
    print('rank 3: cyclic triangles (x,y,z), 1 <= x <= y <= z <= 4, vs BBH:')
    c0, f0 = total, fails
    for x in range(1, 5):
        for y in range(x, 5):
            for z in range(y, 5):
                for q in ((x, -z, y), (x, -y, z)):
                    expect = 'NO' if (x >= 2 and x * x + y * y + z * z - x * y * z <= 4) else 'YES'
                    check(str(q), from_upper(q), expect, show=False)
    print('  %d checks, %d failures' % (total - c0, fails - f0))
    print('random mutation sequences of acyclic quivers (n = 4):')
    c0, f0 = total, fails
    for trial in range(6):
        n = 4
        while True:
            B0 = from_upper(tuple(rnd.randint(0, 3) for _ in range(n * (n - 1) // 2)), n)
            if is_connected(B0): break
        B = B0
        for _ in range(5): B = mutate(B, rnd.randrange(n))
        if is_acyclic(B): continue
        check('random %d' % trial, B, 'YES', reflection_class(B0))
    print('  %d checks, %d failures' % (total - c0, fails - f0))
    print('SELFTEST: %d checks, %d failures' % (total, fails))
    return fails == 0


def main(argv=None):
    ap = argparse.ArgumentParser(description='Decide whether a quiver is mutation-acyclic (exact, always terminates).')
    ap.add_argument('matrix', nargs='?', help='skew-symmetric matrix, e.g. "[[0,1,-2],[-1,0,1],[2,-1,0]]"')
    ap.add_argument('--upper', help='upper-triangle entries b_12,b_13,...,b_{n-1,n} (comma separated)')
    ap.add_argument('--orders', choices=('auto', 'all', 'proper'), default='auto',
                    help="'auto' (default; guaranteed, Theorem P classes + filters), 'all' (guaranteed, all n! orders) or 'proper' (heuristic)")
    ap.add_argument('--json', action='store_true', help='print the result as JSON')
    ap.add_argument('--selftest', action='store_true', help='run the self-test')
    a = ap.parse_args(argv)
    if a.selftest: return 0 if selftest() else 1
    if a.upper: B = from_upper(tuple(int(x) for x in a.upper.replace(' ', '').split(',')))
    elif a.matrix: B = ast.literal_eval(a.matrix)
    else: ap.error('give a matrix, --upper, or --selftest')
    r = decide(B, orders=a.orders)
    print(json.dumps(r.to_dict(), default=str, indent=1) if a.json else report(B, r))
    return 0


if __name__ == '__main__':
    sys.exit(main())
