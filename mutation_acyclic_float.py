#!/usr/bin/env python3
"""Decide whether a quiver is mutation-acyclic, with exact certificates.

Implements the algorithm of writeup/acyclicity.tex ("Deciding mutation-acyclicity of quivers via the Coxeter axis").

Input : a skew-symmetric integer matrix B (b_ij > 0 means b_ij arrows i -> j).
Output: a Result whose .answer is 'YES', 'NO' or 'UNKNOWN'.

YES answers carry a certificate that verify_certificate() re-checks in exact integer arithmetic, independently of how it was
found: the rows of cert['c_vectors'] are real roots of the acyclic quiver cert['acyclic'], they satisfy the Speyer-Thomas
conditions (arXiv:1203.0277, Thm 1.4), and the exchange matrix they determine (ST Thm 7.2 / Nakanishi-Zelevinsky) is B.
Hence B is mutation equivalent to cert['acyclic'].  Finite-type YES answers carry an explicit mutation sequence instead.

NO answers rely on the completeness theorems of the write-up (Theorem B for method='sign', which uses a lemma that is only
sketched there; Theorem B' for method='walk') and on DPS-digit floating point for eigenvectors and height comparisons.
UNKNOWN means a step bound was hit.

method='sign' : the implemented algorithm: sign test on the asymptotic sign patterns, descent at a few values of s,
                certificate search over m.
method='walk' : the axis walk: no sign test; every chamber of one period of the Coxeter axis is tested.
orders='all'  : all n! linear orders.
orders='proper': only rotations of proper cyclic orderings (Fomin-Neville).  A quiver without a proper cyclic ordering is
                answered NO (Neville: mutation-acyclic => totally proper).  Completeness of this restriction is Conjecture P.

Command line:
    python3 mutation_acyclic.py '[[0,1,-2],[-1,0,1],[2,-1,0]]' [--method walk] [--orders proper] [--json]
    python3 mutation_acyclic.py --upper 1,2,-2,0,-2,2          # (b_12, b_13, ..., b_1n, b_23, ..., b_{n-1,n})
    python3 mutation_acyclic.py --selftest
"""
import sys, itertools, json, ast, random, time, argparse
from fractions import Fraction
from collections import deque
from mpmath import mp, mpf, polyroots, matrix as mpmatrix, det as mpdet

DPS = 120
mp.dps = DPS
TINY = mpf(10) ** (-40)


# ----------------------------------------------------------------------------------------------------------------------
# exact integer linear algebra
# ----------------------------------------------------------------------------------------------------------------------

def mat_mul(A, B):
    Bt = list(zip(*B))
    return [[sum(a * b for a, b in zip(r, c)) for c in Bt] for r in A]

def transpose(A):
    return [list(r) for r in zip(*A)]

def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]

def inv_unitri(U):
    """inverse of an upper unitriangular integer matrix (exact, integer)."""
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
    """exact inverse of a unimodular integer matrix; None if not unimodular."""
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

def charpoly(A):
    """Faddeev-LeVerrier: integer coefficients [1, c1, ..., cn] of det(x - A)."""
    n = len(A); M = identity(n); cs = [1]
    for k in range(1, n + 1):
        AM = mat_mul(A, M)
        c = -Fraction(sum(AM[i][i] for i in range(n)), k)
        cs.append(c)
        M = [[AM[i][j] + (c if i == j else 0) for j in range(n)] for i in range(n)]
    assert all(c.denominator == 1 for c in cs[1:])
    return [int(c) for c in cs]


# ----------------------------------------------------------------------------------------------------------------------
# quivers
# ----------------------------------------------------------------------------------------------------------------------

def check_skew(B):
    n = len(B)
    if any(len(r) != n for r in B): raise ValueError("B must be square")
    for i in range(n):
        for j in range(n):
            if not isinstance(B[i][j], int): raise ValueError("B must have integer entries")
            if B[i][j] != -B[j][i]: raise ValueError("B must be skew-symmetric")

def from_upper(q, n=None):
    """matrix from the upper-triangle tuple (b_12, b_13, ..., b_1n, b_23, ...)."""
    if n is None:
        n = int(round((1 + (1 + 8 * len(q)) ** 0.5) / 2))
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

def topological_order(B):
    """an order in which all arrows go forward, or None if B has an oriented cycle."""
    n = len(B); rem = set(range(n)); order = []
    while rem:
        src = [v for v in sorted(rem) if all(B[w][v] <= 0 for w in rem)]
        if not src: return None
        order.append(src[0]); rem.discard(src[0])
    return order

def is_acyclic(B):
    return topological_order(B) is not None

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
    """lexicographically smallest upper tuple over all relabellings (n! work)."""
    n = len(B); best = None
    for p in itertools.permutations(range(n)):
        t = tuple(B[p[i]][p[j]] for i in range(n) for j in range(i + 1, n))
        if best is None or t < best: best = t
    return best

def reflection_class(B0):
    """canonical representative (upper tuple) of the sink/source reflection class of an acyclic quiver.  Two acyclic
    quivers are mutation equivalent iff these agree (Caldero-Keller)."""
    n = len(B0); seen = {canonical(B0)}; stack = [B0]
    while stack:
        X = stack.pop()
        for v in range(n):
            if all(X[v][w] <= 0 for w in range(n)) or all(X[v][w] >= 0 for w in range(n)):
                Y = mutate(X, v); cY = canonical(Y)
                if cY not in seen: seen.add(cY); stack.append(Y)
    return min(seen)

def companion(B, order):
    """unipotent companion U(B, sigma): U_aa = 1, U_ab = -b_{sigma_a sigma_b} (a < b), 0 below the diagonal."""
    n = len(B)
    return [[1 if a == b else (-B[order[a]][order[b]] if a < b else 0) for b in range(n)] for a in range(n)]

def coxeter(U):
    """c = -U^{-1} U^T."""
    return [[-x for x in r] for r in mat_mul(inv_unitri(U), transpose(U))]

def coxeter_inverse(U):
    """c^{-1} = -U^{-T} U."""
    return [[-x for x in r] for r in mat_mul(transpose(inv_unitri(U)), U)]

def sym(U):
    n = len(U); return [[U[i][j] + U[j][i] for j in range(n)] for i in range(n)]


# ----------------------------------------------------------------------------------------------------------------------
# proper cyclic orderings (Fomin-Neville)
# ----------------------------------------------------------------------------------------------------------------------

def proper_cyclic_orders(B):
    """cyclic orders (tuples starting with vertex 0) in which every 2-path a -> v -> b has v strictly between a and b
    going clockwise from a."""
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


# ----------------------------------------------------------------------------------------------------------------------
# spectral data of the Coxeter matrix
# ----------------------------------------------------------------------------------------------------------------------

def _pdiv(p, d):
    p = list(p); q = []
    while len(p) >= len(d):
        c = p[0]; q.append(c)
        for i in range(len(d)): p[i] -= c * d[i]
        p.pop(0)
    return q, all(x == 0 for x in p)

_CYC = {}
def cyclotomic(d):
    if d not in _CYC:
        p = [1] + [0] * (d - 1) + [-1]
        for e in range(1, d):
            if d % e == 0: p, ok = _pdiv(p, cyclotomic(e)); assert ok
        _CYC[d] = p
    return _CYC[d]

def strip_cyclotomic(cp):
    """remove all cyclotomic factors (phi(d) >= sqrt(d/2), so d <= 2 n^2 suffices)."""
    g = list(cp); n = len(cp) - 1
    for d in range(1, 2 * n * n + 3):
        c = cyclotomic(d)
        if len(c) - 1 > n: continue
        while len(g) >= len(c):
            q, ok = _pdiv(g, c)
            if not ok: break
            g = q
    return g

def _sdet(M):
    try: return mpdet(M)
    except (TypeError, ZeroDivisionError): return mpf(0)

def kernel_vec(M):
    """a kernel vector of a numerically singular n x n matrix of rank n-1 (best column of the adjugate)."""
    n = M.rows; best = None
    for r in range(n):
        v = []
        for j in range(n):
            sub = mpmatrix(n - 1, n - 1); ii = 0
            for i in range(n):
                if i == r: continue
                jj = 0
                for l in range(n):
                    if l == j: continue
                    sub[ii, jj] = M[i, l]; jj += 1
                ii += 1
            v.append((-1) ** (r + j) * _sdet(sub))
        nv = max(abs(x) for x in v)
        if best is None or nv > best[0]: best = (nv, v)
    return best[1]

def spectral(U):
    """-> dict(type='unit'|'other'|'fail'|'wild', ...).  'wild': the spectral radius rho > 1 of c is a simple, strictly
    dominant, real eigenvalue; lam_p, lam_m are left eigenvectors for rho, 1/rho (sup-norm 1), with the relative sign
    chosen so that chi_U(x, x) > 0 where lam_p + lam_m = chi_U(x, -)."""
    n = len(U); c = coxeter(U); cp = charpoly(c)
    g = strip_cyclotomic(cp)
    if len(g) <= 1: return dict(type='unit', charpoly=cp)
    try: roots = polyroots(g, maxsteps=4000, extraprec=600)
    except Exception: return dict(type='fail', charpoly=cp)
    roots = sorted(roots, key=lambda z: -abs(z)); r0 = roots[0]
    if abs(r0) <= 1 + mpf(10) ** (-20): return dict(type='fail', charpoly=cp)
    if abs(r0.imag) > TINY or r0.real < 0: return dict(type='other', charpoly=cp)
    if len(roots) > 1 and abs(abs(roots[1]) - abs(r0)) < TINY: return dict(type='other', charpoly=cp)
    rho = r0.real
    cm = mpmatrix(c); cT = cm.T; I = mp.eye(n)
    lp = kernel_vec(cT - rho * I); lm = kernel_vec(cT - I / rho)
    for l, mu in ((lp, rho), (lm, 1 / rho)):
        res = max(abs(sum(l[i] * cm[i, j] for i in range(n)) - mu * l[j]) for j in range(n))
        if res > mpf(10) ** (-50) * max(abs(x) for x in l): return dict(type='fail', charpoly=cp)
    sp, sm = max(abs(x) for x in lp), max(abs(x) for x in lm)
    a = [x / sp for x in lp]; b = [x / sm for x in lm]
    Ui = inv_unitri(U)
    ph = [a[k] + b[k] for k in range(n)]
    x = [sum(Ui[j][k] * ph[j] for j in range(n)) for k in range(n)]
    q = sum(ph[k] * x[k] for k in range(n))
    if abs(q) < TINY: return dict(type='fail', charpoly=cp)
    if q < 0: b = [-y for y in b]
    return dict(type='wild', rho=rho, lam_p=a, lam_m=b, charpoly=cp)


# ----------------------------------------------------------------------------------------------------------------------
# sign test, descent, certificate
# ----------------------------------------------------------------------------------------------------------------------

def st_ok(U, eps):
    """Speyer-Thomas conditions in companion form: same sign a<b: U_ab <= 0; negative before positive: U_ab = 0."""
    n = len(U)
    if any(e == 0 for e in eps): return False
    for a in range(n):
        for b in range(a + 1, n):
            if eps[a] == eps[b] and U[a][b] > 0: return False
            if eps[a] == -1 and eps[b] == 1 and U[a][b] != 0: return False
    return True

def _sgn(x):
    return 1 if x > TINY else (-1 if x < -TINY else 0)

def sign_patterns(U, lam_p, lam_m):
    out = []
    for name, l in (('+', lam_p), ('-', lam_m)):
        e = [_sgn(x) for x in l]
        if 0 in e: continue
        for g in (1, -1):
            if st_ok(U, [g * x for x in e]): out.append((name, g))
    return out

def descent(U, phi, max_steps=5000, max_coef=10 ** 45):
    """greedy height descent from the standard basis towards the functional phi.
    -> (kind, Gamma rows, steps), kind in 'obtuse', 'stuck', 'timeout', 'diverged'."""
    n = len(U); S = sym(U)
    G = [[int(i == j) for i in range(n)] for j in range(n)]
    def ht(v): return sum(phi[k] * v[k] for k in range(n))
    h = [ht(v) for v in G]; sg = [1] * n
    for i in range(n):
        if h[i] < 0: G[i] = [-x for x in G[i]]; h[i] = -h[i]; sg[i] = -1
    Gs = [[sg[i] * sg[j] * S[i][j] for j in range(n)] for i in range(n)]     # symmetric Gram of the current basis
    steps = 0; one = 1 - mpf(10) ** (-30)
    while steps < max_steps:
        best = None
        for i in range(n):
            for j in range(n):
                a = Gs[i][j]
                if i == j or a <= 0: continue
                nh = abs(h[i] - a * h[j])
                if nh < h[i] * one and (best is None or h[i] - nh > best[0]): best = (h[i] - nh, i, j, a)
        if best is None:
            acute = any(Gs[i][j] > 0 for i in range(n) for j in range(i + 1, n))
            return ('stuck' if acute else 'obtuse', G, steps)
        _, i, j, a = best
        v = [G[i][k] - a * G[j][k] for k in range(n)]; hv = ht(v); e = 1
        if hv < 0: v = [-x for x in v]; hv = -hv; e = -1
        G[i] = v; h[i] = hv
        for k in range(n):
            if k != i:
                Gs[i][k] = e * (Gs[i][k] - a * Gs[j][k]); Gs[k][i] = Gs[i][k]
        steps += 1
        if max(abs(x) for x in v) > max_coef: return ('diverged', G, steps)
    return ('timeout', G, steps)

def gram(U, G):
    return mat_mul(mat_mul(G, U), transpose(G))

def tri_order(Gm):
    """order pi making the Gram matrix upper unitriangular, or None."""
    n = len(Gm); rem = set(range(n)); order = []
    if any(Gm[i][i] != 1 for i in range(n)): return None
    while rem:
        cand = [v for v in rem if all(Gm[x][v] == 0 for x in rem if x != v)]
        if not cand: return None
        v = min(cand); order.append(v); rem.discard(v)
    return order

def acyclic_from_gamma(U, G):
    """if the Gram matrix of Gamma is upper unitriangular with nonpositive off-diagonal entries in some order pi:
    (B0, pi) with B0 the acyclic quiver in that (topological) labelling; vertex x of B0 <-> gamma_{pi[x]}.  Else None."""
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
    """cross the wall gamma_i: gamma_i -> -gamma_i, gamma_j -> s_{gamma_i}(gamma_j) = gamma_j - (gamma_i, gamma_j) gamma_i."""
    n = len(U); S = sym(U); gi = G[i]
    Sgi = [sum(gi[a] * S[a][b] for a in range(n)) for b in range(n)]
    out = []
    for j, gj in enumerate(G):
        if j == i: out.append([-x for x in gi])
        else:
            p = sum(Sgi[b] * gj[b] for b in range(n))
            out.append([gj[k] - p * gi[k] for k in range(n)])
    return out


class OrderData:
    """per-order data: companion, Coxeter matrix, spectral data, cached powers of c."""
    def __init__(self, B, order):
        self.order = tuple(order); self.U = companion(B, order); self.n = len(B)
        self.sp = spectral(self.U); self.type = self.sp['type']
        if self.type == 'wild':
            self.rho, self.lam_p, self.lam_m = self.sp['rho'], self.sp['lam_p'], self.sp['lam_m']
        self._pow = None

    def powers(self, window):
        """[(m, c^m)] for m = 0, 1, -1, 2, -2, ..., +-window (exact)."""
        if self._pow is None or len(self._pow) < 2 * window + 1:
            c = coxeter(self.U); ci = coxeter_inverse(self.U); n = self.n
            out = [(0, identity(n))]; Pp = identity(n); Pm = identity(n)
            for m in range(1, window + 1):
                Pp = mat_mul(c, Pp); Pm = mat_mul(ci, Pm)
                out.append((m, Pp)); out.append((-m, Pm))
            self._pow = out
        return self._pow[:2 * window + 1]

    def phi(self, theta):
        """axis functional theta * lam_p + lam_m (a positive multiple of s*lam_p + lam_m/s for theta = s^2)."""
        return [theta * self.lam_p[k] + self.lam_m[k] for k in range(self.n)]


def certify(od, G, window=40):
    """search m with C_m = (coordinates of c^m e_k in the basis Gamma)_k sign-coherent and satisfying st_ok (up to a global
    sign).  -> (m, C, eps) or None."""
    Gi = int_inverse(G)
    if Gi is None: return None
    for m, P in od.powers(window):
        C = mat_mul(transpose(P), Gi); eps = []
        for r in C:
            if all(x >= 0 for x in r) and any(r): eps.append(1)
            elif all(x <= 0 for x in r) and any(r): eps.append(-1)
            else: eps = None; break
        if eps is None: continue
        if st_ok(od.U, eps): return (m, C, eps)
        neg = [-x for x in eps]
        if st_ok(od.U, neg): return (m, [[-x for x in r] for r in C], neg)
    return None

def package(od, G, B0, pi, ce, s=None):
    m, C, eps = ce; n = od.n
    V = [[C[k][pi[x]] for x in range(n)] for k in range(n)]
    return dict(kind='c-vectors', order=od.order, acyclic=B0, c_vectors=V, m=m, signs=eps, gamma=G, pi=list(pi),
                s=(float(s) if s is not None else None))


# ----------------------------------------------------------------------------------------------------------------------
# independent certificate check
# ----------------------------------------------------------------------------------------------------------------------

def is_real_root(v, S0):
    """exact test whether v is a real root for the symmetric form S0 = U0 + U0^T of an acyclic quiver (simple reflections
    reduce a positive real root to a simple root, strictly lowering the height)."""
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
    """exact check of a certificate, independent of the search.  -> (ok, message)."""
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
    U0 = companion(B0, list(range(n))); S0 = sym(U0)
    signs = []
    for v in V:
        if all(x >= 0 for x in v) and any(v): signs.append(1)
        elif all(x <= 0 for x in v) and any(v): signs.append(-1)
        else: return (False, 'a c-vector is not sign-coherent')
        if not is_real_root(v, S0): return (False, 'a c-vector is not a real root')
    if abs(frac_det(V)) != 1: return (False, 'c-vectors are not a unimodular basis')
    def chi(x, y): return sum(x[i] * U0[i][j] * y[j] for i in range(n) for j in range(n))
    def sform(x, y): return sum(x[i] * S0[i][j] * y[j] for i in range(n) for j in range(n))
    for a in range(n):                                                         # ST condition (2)
        for b in range(a + 1, n):
            if signs[a] == signs[b] and sform(V[a], V[b]) > 0: return (False, 'ST condition (2) fails')
    order = [k for k in range(n) if signs[k] == 1] + [k for k in range(n) if signs[k] == -1]     # ST condition (3)
    P = identity(n)
    for k in order: P = mat_mul(P, _refl_matrix(V[k], S0))
    E = identity(n)
    for i in range(n): E = mat_mul(E, _refl_matrix([int(j == i) for j in range(n)], S0))
    if P != E: return (False, 'ST condition (3) fails')
    for a in range(n):                                                         # exchange matrix (ST Thm 7.2 / NZ)
        for b in range(n):
            if chi(V[b], V[a]) - chi(V[a], V[b]) != B[sigma[a]][sigma[b]]: return (False, 'exchange matrix mismatch')
    return (True, 'c-vectors of a seed of the acyclic quiver with exchange matrix B (Speyer-Thomas Thm 1.4 + Thm 7.2)')


# ----------------------------------------------------------------------------------------------------------------------
# finite type
# ----------------------------------------------------------------------------------------------------------------------

def finite_search(B, limit=5000):
    """BFS over the mutation class (up to relabelling for n <= 6).  -> ('YES', path, acyclic) | ('NOT_FINITE',) |
    ('NO',) | ('UNKNOWN',).  For n >= 3 a mutation-finite class has all |b_ij| <= 2 (Felikson-Shapiro-Tumarkin)."""
    n = len(B); key = canonical if n <= 6 else (lambda X: tuple(map(tuple, X)))
    seen = {key(B)}; dq = deque([(B, [])])
    while dq:
        X, path = dq.popleft()
        if is_acyclic(X): return ('YES', path, X)
        if n >= 3 and max(abs(x) for r in X for x in r) > 2: return ('NOT_FINITE',)
        for k in range(n):
            Y = mutate(X, k); ky = key(Y)
            if ky not in seen:
                seen.add(ky)
                if len(seen) > limit: return ('UNKNOWN',)
                dq.append((Y, path + [k]))
    return ('NO',)


# ----------------------------------------------------------------------------------------------------------------------
# per-order analysis
# ----------------------------------------------------------------------------------------------------------------------

DECISIVE = {'tri-cert', 'tri-nocert', 'tri-disconnected', 'obtuse-nontri', 'stuck'}

class Options:
    def __init__(self, s_values=(Fraction(137, 100), Fraction(613, 1000), Fraction(291, 100)),
                 s_extra=tuple(Fraction(k) for k in range(1, 9)) + tuple(Fraction(1, k) for k in range(2, 9)),
                 max_steps=5000, max_coef=10 ** 45, cert_window=40, finite_limit=5000):
        self.s_values = tuple(s_values); self.s_extra = tuple(s_extra); self.max_steps = max_steps
        self.max_coef = max_coef; self.cert_window = cert_window; self.finite_limit = finite_limit

def _mp(s):
    s = Fraction(s); return mpf(s.numerator) / s.denominator

def _try_s(od, s, opt):
    sm = _mp(s); n = od.n
    phi = [sm * od.lam_p[k] + od.lam_m[k] / sm for k in range(n)]
    kind, G, _ = descent(od.U, phi, opt.max_steps, opt.max_coef)
    if kind != 'obtuse': return kind, None
    aq = acyclic_from_gamma(od.U, G)
    if aq is None: return 'obtuse-nontri', None
    B0, pi = aq
    if not is_connected(B0): return 'tri-disconnected', None
    ce = certify(od, G, opt.cert_window)
    if ce is None: return 'tri-nocert', None
    return 'tri-cert', package(od, G, B0, pi, ce, s)

def analyse_sign(od, opt):
    """method 'sign'.  -> (status, certificate): status in yes / nosign / rejected / undecided / nocert."""
    if not sign_patterns(od.U, od.lam_p, od.lam_m): return 'nosign', None
    kinds = []
    for s in opt.s_values:
        k, cert = _try_s(od, s, opt); kinds.append(k)
        if cert: return 'yes', cert
    if not any(k in DECISIVE for k in kinds):
        for s in opt.s_extra:
            k, cert = _try_s(od, s, opt); kinds.append(k)
            if cert: return 'yes', cert
            if k in DECISIVE: break
    if 'tri-nocert' in kinds: return 'nocert', None          # should not happen (write-up, Lemma 5.13); treated as undecided
    if not any(k in DECISIVE for k in kinds): return 'undecided', None
    return 'rejected', None

def analyse_walk(od, opt):
    """method 'walk' (axis walk, write-up Algorithm 3).  Start in the axis chamber found by a descent, then cross walls along
    theta -> theta*lam_p + lam_m through one period theta -> rho^2 theta, testing every chamber (C_m in a chamber is C_0 in
    its c^{-m}-translate, so testing a window of m in each chamber of one period covers the axis)."""
    n = od.n; start = None
    for s in opt.s_values + opt.s_extra:
        sm = _mp(s)
        kind, G, _ = descent(od.U, [sm * od.lam_p[k] + od.lam_m[k] / sm for k in range(n)], opt.max_steps, opt.max_coef)
        if kind == 'obtuse': start = (s, G); break
        if kind == 'stuck': return 'rejected', None
    if start is None: return 'undecided', None
    s, G = start; theta0 = _mp(s) ** 2; target = od.rho ** 2 * theta0
    for _ in range(n + 1):
        aq = acyclic_from_gamma(od.U, G)
        if aq is None: return 'rejected', None               # every axis chamber at a seed order is a slice chamber
        B0, pi = aq
        if not is_connected(B0): return 'rejected', None
        ce = certify(od, G, opt.cert_window)
        if ce: return 'yes', package(od, G, B0, pi, ce, s)
        hi = None
        for i, g in enumerate(G):
            A = sum(od.lam_p[k] * g[k] for k in range(n)); Bc = sum(od.lam_m[k] * g[k] for k in range(n))
            if A < 0:
                th = -Bc / A
                if hi is None or th < hi[0]: hi = (th, i)
        if hi is None or hi[0] >= target: return 'rejected', None
        G = reflect_basis(od.U, G, hi[1])
    return 'rejected', None                                    # more than n walls in one period: not a seed order


# ----------------------------------------------------------------------------------------------------------------------
# main entry points
# ----------------------------------------------------------------------------------------------------------------------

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
        if self.certificate:
            d['certificate'] = {k: v for k, v in self.certificate.items()}
        if self.components:
            d['components'] = [dict(vertices=vs, result=r.to_dict()) for vs, r in self.components]
        return d


def _decide_connected(B, method, orders, opt):
    n = len(B); t0 = time.time()
    if is_acyclic(B):
        return Result('YES', 'the quiver is acyclic', dict(kind='acyclic-input', acyclic=[list(r) for r in B]),
                      seconds=time.time() - t0)
    if orders == 'proper':
        ords = proper_rotations(B)
        if not ords:
            return Result('NO', 'no proper cyclic ordering (Neville: mutation-acyclic quivers are totally proper)',
                          stats=dict(proper_orders=0), seconds=time.time() - t0)
    elif orders == 'all':
        ords = itertools.permutations(range(n))
    else:
        ords = [tuple(o) for o in orders]
    stats = dict(orders=0, unit=0, other=0, fail=0, wild=0, nosign=0, rejected=0, undecided=0, nocert=0)
    analyse = analyse_walk if method == 'walk' else analyse_sign
    for o in ords:
        stats['orders'] += 1
        od = OrderData(B, o)
        if od.type != 'wild': stats[od.type] += 1; continue
        stats['wild'] += 1
        status, cert = analyse(od, opt)
        if status == 'yes':
            return Result('YES', 'certificate found at order %s (method %s)' % (od.order, method), cert, stats=stats,
                          seconds=time.time() - t0)
        stats[status] += 1
    if stats['unit'] or stats['fail']:
        f = finite_search(B, opt.finite_limit); stats['finite_search'] = f[0]
        if f[0] == 'YES':
            return Result('YES', 'finite mutation class contains an acyclic quiver',
                          dict(kind='mutation-path', path=f[1], acyclic=f[2]), stats=stats, seconds=time.time() - t0)
        if f[0] == 'NO':
            return Result('NO', 'finite mutation class without acyclic quiver', stats=stats, seconds=time.time() - t0)
        if f[0] == 'UNKNOWN': stats['undecided'] += 1
    if stats['undecided'] or stats['nocert'] or stats['fail']:
        return Result('UNKNOWN', 'step bounds hit at %d orders' % (stats['undecided'] + stats['nocert'] + stats['fail']),
                      stats=stats, seconds=time.time() - t0)
    return Result('NO', 'no order yields a certificate (method %s, orders %s)' % (method, orders if isinstance(orders, str)
                  else 'given'), stats=stats, seconds=time.time() - t0)


def decide(B, method='sign', orders='all', options=None, verify=True):
    """Decide mutation-acyclicity of the quiver B.

    method : 'sign' (sign test + descent at a few values of s) or 'walk' (axis walk through one period of the Coxeter axis).
    orders : 'all', 'proper', or an explicit list of linear orders (tuples of 0-based vertices).
    options: an Options instance (values of s, step bounds, certificate window, finite-search limit).
    verify : re-check every YES certificate with verify_certificate (raises AssertionError on failure).
    """
    if method not in ('sign', 'walk'): raise ValueError("method must be 'sign' or 'walk'")
    B = [list(map(int, r)) for r in B]; check_skew(B); opt = options or Options(); t0 = time.time()
    comps = components(B)
    if len(comps) == 1:
        r = _decide_connected(B, method, orders, opt)
        if verify and r.answer == 'YES':
            ok, msg = verify_certificate(B, r.certificate); assert ok, msg
        return r
    if orders not in ('all', 'proper'): raise ValueError('explicit orders are only supported for connected quivers')
    results = []
    for comp in comps:
        Bc = [[B[i][j] for j in comp] for i in comp]
        r = _decide_connected(Bc, method, orders, opt)
        if verify and r.answer == 'YES':
            ok, msg = verify_certificate(Bc, r.certificate); assert ok, msg
        results.append((comp, r))
    answers = [r.answer for _, r in results]
    ans = 'NO' if 'NO' in answers else ('UNKNOWN' if 'UNKNOWN' in answers else 'YES')
    return Result(ans, 'disconnected: decided componentwise', components=results, seconds=time.time() - t0)


def acyclic_classes(result):
    """sorted reflection-class representatives of the acyclic quivers of a YES result (one per component)."""
    rs = [r for _, r in result.components] if result.components else [result]
    return sorted(reflection_class(r.acyclic) for r in rs)


def equivalent(B1, B2, **kw):
    """mutation equivalence when at least one quiver is mutation-acyclic.
    -> 'YES' | 'NO' | 'BOTH_MUTATION_CYCLIC' (not decided by this algorithm) | 'UNKNOWN'."""
    if len(B1) != len(B2): return 'NO'
    r1, r2 = decide(B1, **kw), decide(B2, **kw)
    if 'UNKNOWN' in (r1.answer, r2.answer): return 'UNKNOWN'
    if r1.answer == r2.answer == 'NO': return 'BOTH_MUTATION_CYCLIC'
    if r1.answer != r2.answer: return 'NO'
    return 'YES' if acyclic_classes(r1) == acyclic_classes(r2) else 'NO'


# ----------------------------------------------------------------------------------------------------------------------
# reporting, self-test, command line
# ----------------------------------------------------------------------------------------------------------------------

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
        elif c['kind'] == 'mutation-path':
            lines.append('mutation sequence (0-based vertices, applied left to right): %s' % (c['path'],))
        ok, msg = verify_certificate(B, c)
        lines.append('independent check: %s (%s)' % ('OK' if ok else 'FAILED', msg))
    return '\n'.join(lines)


def selftest(methods=('sign', 'walk'), verbose=True):
    """small regression test against known answers (Fomin-Neville pair, Markov, rank 3 vs Beineke-Bruestle-Hille,
    random mutation sequences of acyclic quivers)."""
    rnd = random.Random(7); fails = 0; total = 0
    def check(name, B, expect, cls=None):
        nonlocal fails, total
        for meth in methods:
            total += 1; t = time.time(); r = decide(B, method=meth)
            ok = r.answer == expect
            if ok and cls is not None: ok = acyclic_classes(r) == [cls]
            if not ok: fails += 1
            if verbose or not ok:
                print('  %-4s %-6s %-28s expect %-3s got %-7s %5.2fs' % ('ok' if ok else 'FAIL', meth, name, expect, r.answer,
                                                                        time.time() - t), flush=True)
    print('Fomin-Neville pair, Markov quiver, worked example:')
    check('FN Q (1,2,-2,0,-2,2)', from_upper((1, 2, -2, 0, -2, 2)), 'NO')
    check("FN Q' (-1,2,0,0,-2,-2)", from_upper((-1, 2, 0, 0, -2, -2)), 'YES')
    check('Markov (2,-2,2)', from_upper((2, -2, 2)), 'NO')
    B0 = from_upper((2, 1, 0, 3, 1, 2)); B = B0
    for k in (1, 3, 0, 2, 1): B = mutate(B, k)
    check('mutated (0,7,-110,-5,79,-379)', B, 'YES', reflection_class(B0))
    print('rank 3: cyclic triangles (x,y,z), 1 <= x <= y <= z <= 5, vs BBH:')
    v0 = verbose; verbose = False; c0 = total; f0 = fails
    for x in range(1, 6):
        for y in range(x, 6):
            for z in range(y, 6):
                for q in ((x, -z, y), (x, -y, z)):
                    expect = 'NO' if (x >= 2 and x * x + y * y + z * z - x * y * z <= 4) else 'YES'
                    check(str(q), from_upper(q), expect)
    print('  %d checks, %d failures' % (total - c0, fails - f0))
    print('random mutation sequences of acyclic quivers (n = 4, 5):')
    c0 = total; f0 = fails
    for trial in range(12):
        n = 4 if trial < 8 else 5
        while True:
            B0 = from_upper(tuple(rnd.randint(0, 3) for _ in range(n * (n - 1) // 2)), n)
            if is_connected(B0): break
        B = B0
        for _ in range(6): B = mutate(B, rnd.randrange(n))
        if is_acyclic(B): continue
        check('random %d' % trial, B, 'YES', reflection_class(B0))
    print('  %d checks, %d failures' % (total - c0, fails - f0))
    verbose = v0
    print('SELFTEST: %d checks, %d failures' % (total, fails))
    return fails == 0


def main(argv=None):
    ap = argparse.ArgumentParser(description='Decide whether a quiver is mutation-acyclic (exact certificates).')
    ap.add_argument('matrix', nargs='?', help='skew-symmetric matrix, e.g. "[[0,1,-2],[-1,0,1],[2,-1,0]]"')
    ap.add_argument('--upper', help='upper-triangle entries b_12,b_13,...,b_{n-1,n} (comma separated)')
    ap.add_argument('--method', choices=('sign', 'walk'), default='sign', help="'sign' (default) or 'walk' (axis walk)")
    ap.add_argument('--orders', choices=('all', 'proper'), default='all', help='linear orders to try (default all)')
    ap.add_argument('--window', type=int, default=40, help='certificate search window |m| <= window (default 40)')
    ap.add_argument('--steps', type=int, default=5000, help='descent step bound (default 5000)')
    ap.add_argument('--json', action='store_true', help='print the result as JSON')
    ap.add_argument('--selftest', action='store_true', help='run the self-test')
    a = ap.parse_args(argv)
    if a.selftest:
        return 0 if selftest() else 1
    if a.upper:
        B = from_upper(tuple(int(x) for x in a.upper.replace(' ', '').split(',')))
    elif a.matrix:
        B = ast.literal_eval(a.matrix)
    else:
        ap.error('give a matrix, --upper, or --selftest')
    r = decide(B, method=a.method, orders=a.orders, options=Options(cert_window=a.window, max_steps=a.steps))
    if a.json:
        print(json.dumps(r.to_dict(), default=str, indent=1))
    else:
        print(report(B, r))
    return 0


if __name__ == '__main__':
    sys.exit(main())
