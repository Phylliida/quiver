#!/usr/bin/env python3
"""Casals' graded Euler matrix E(t) (arXiv:2608.12484, Prop 3.6) of a graded quiver, its determinant, and
invariant factors of coker E(t) over Q[t] and F_p[t] (exact, via sympy polynomials).

A graded quiver is a dict {(i, j): [degrees of the arrows i -> j]} on vertices 0..n-1.
E(t)_{ij} = (1 - t) delta_ij - sum_{a: j -> i} t^{d(a)} + sum_{a: i -> j} t^{1 - d(a)}.
"""
import sympy
from sympy import Poly, symbols, factor_list, cyclotomic_poly, gcd as sgcd

t = symbols('t')


def graded_from_divide(D):
    """Casals §6.4 (eq. canonical-divide-grading): plus -> minus arrows have degree 1, all others degree 0."""
    n = len(D.B); G = {}
    for i in range(n):
        for j in range(n):
            if D.B[i][j] > 0:
                d1 = D.deg1[i][j]
                G[(i, j)] = [1] * d1 + [0] * (D.B[i][j] - d1)
    return G


def graded_descent(B, order):
    """Descent grading of a linear order (list of vertices, first = smallest): degree 1 iff the arrow goes down."""
    pos = {v: k for k, v in enumerate(order)}
    n = len(B); G = {}
    for i in range(n):
        for j in range(n):
            if B[i][j] > 0:
                G[(i, j)] = [0 if pos[i] < pos[j] else 1] * B[i][j]
    return G


def B_of(G, n):
    B = [[0] * n for _ in range(n)]
    for (i, j), ds in G.items():
        B[i][j] += len(ds); B[j][i] -= len(ds)
    return B


def euler_matrix(G, n):
    """Return E as a list of lists of sympy expressions in t (Laurent allowed)."""
    E = [[(1 - t) if i == j else sympy.Integer(0) for j in range(n)] for i in range(n)]
    for (i, j), ds in G.items():
        for d in ds:
            E[j][i] -= t ** d            # arrow i -> j contributes -t^d to E_{ji}
            E[i][j] += t ** (1 - d)      # and t^{1-d} to E_{ij}
    return E


def _poly_matrix(E):
    """Multiply rows by powers of t so that all entries are polynomials; return (matrix of Poly, total shift)."""
    n = len(E); rows = []; shift = 0
    for i in range(n):
        ex = [sympy.expand(E[i][j]) for j in range(n)]
        m = 0
        for e in ex:
            for term in sympy.Add.make_args(e):
                if term != 0:
                    m = min(m, int(term.as_coeff_exponent(t)[1]))
        shift += -m
        rows.append([Poly(sympy.expand(e * t ** (-m)), t, domain='ZZ') for e in ex])
    return rows, shift


def bareiss_det(M):
    """Fraction-free determinant of a matrix of Polys over ZZ."""
    n = len(M)
    if n == 0:
        return Poly(1, t, domain='ZZ')
    A = [row[:] for row in M]
    sign = 1; prev = Poly(1, t, domain='ZZ')
    for k in range(n - 1):
        if A[k][k].is_zero:
            sw = next((i for i in range(k + 1, n) if not A[i][k].is_zero), None)
            if sw is None:
                return Poly(0, t, domain='ZZ')
            A[k], A[sw] = A[sw], A[k]; sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[i][j] * A[k][k] - A[i][k] * A[k][j]
                q, r = num.div(prev)
                assert r.is_zero
                A[i][j] = q
        prev = A[k][k]
    d = A[n - 1][n - 1]
    return d if sign == 1 else -d


def normalise(p):
    """Divide out t^k and the sign of the leading coefficient."""
    if p.is_zero:
        return p
    mons = p.monoms()
    low = min(m[0] for m in mons)
    q = Poly(sympy.expand(p.as_expr() / t ** low), t, domain='ZZ')
    if q.LC() < 0:
        q = -q
    return q


def det_E(G, n):
    rows, _ = _poly_matrix(euler_matrix(G, n))
    return normalise(bareiss_det(rows))


def cyclotomic_factorisation(p):
    """Return {m: multiplicity} if p (normalised) is a product of cyclotomic polynomials, else None."""
    p = normalise(p); out = {}
    c, facs = factor_list(p.as_expr(), t)
    if abs(c) != 1:
        return None
    for f, e in facs:
        f = Poly(f, t)
        deg = f.degree(); found = None
        for m in range(1, 400):
            if sympy.totient(m) == deg and Poly(cyclotomic_poly(m, t), t) in (f, -f):
                found = m; break
        if found is None:
            return None
        out[found] = out.get(found, 0) + e
    return out


def brieskorn(a, b):
    """Characteristic polynomial of the monodromy of x^a + y^b: (t^L - 1)^d (t - 1) / ((t^a - 1)(t^b - 1))."""
    from math import gcd
    d = gcd(a, b); L = a * b // d
    num = sympy.expand((t ** L - 1) ** d * (t - 1))
    den = sympy.expand((t ** a - 1) * (t ** b - 1))
    q, r = sympy.div(num, den, t)
    assert r == 0
    return Poly(q, t, domain='ZZ')


def from_cyclotomic(dct):
    e = sympy.Integer(1)
    for m, k in dct.items():
        e *= cyclotomic_poly(m, t) ** k
    return Poly(sympy.expand(e), t, domain='ZZ')


def D_alex(k):
    """Casals eq. (D): Delta_{D_k} = (t-1)(t^{k-1}-1) (k even), (t-1)(t^{k-1}+1) (k odd)."""
    return Poly(sympy.expand((t - 1) * (t ** (k - 1) + (-1 if k % 2 == 0 else 1))), t, domain='ZZ')


# ---------------- invariant factors of coker E over Q[t] and F_p[t] ----------------------------------------------

def _smith_field(M, domain):
    """Invariant factors (monic, nonconstant ones, as Polys) of a polynomial matrix over a field."""
    n = len(M); m = len(M[0])
    A = [[Poly(M[i][j].as_expr(), t, domain=domain) for j in range(m)] for i in range(n)]
    facs = []
    r0 = 0
    for c0 in range(min(n, m)):
        while True:
            piv = None
            for i in range(r0, n):
                for j in range(c0, m):
                    if not A[i][j].is_zero and (piv is None or A[i][j].degree() < A[piv[0]][piv[1]].degree()):
                        piv = (i, j)
            if piv is None:
                return facs, r0
            i, j = piv
            A[r0], A[i] = A[i], A[r0]
            for row in A:
                row[c0], row[j] = row[j], row[c0]
            p = A[r0][c0]
            clean = True
            for i in range(r0 + 1, n):
                if not A[i][c0].is_zero:
                    q, r = A[i][c0].div(p)
                    A[i] = [x - q * y for x, y in zip(A[i], A[r0])]
                    if not A[i][c0].is_zero:
                        clean = False
            for j in range(c0 + 1, m):
                if not A[r0][j].is_zero:
                    q, r = A[r0][j].div(p)
                    for row in A:
                        row[j] = row[j] - q * row[c0]
                    if not A[r0][j].is_zero:
                        clean = False
            if clean:
                bad = None
                for i in range(r0 + 1, n):
                    for j in range(c0 + 1, m):
                        if not A[i][j].rem(p).is_zero:
                            bad = i; break
                    if bad is not None:
                        break
                if bad is not None:
                    A[r0] = [x + y for x, y in zip(A[r0], A[bad])]
                    continue
                facs.append(p.monic())
                r0 += 1
                break
    return facs, r0


def invariant_factors(G, n, p=None):
    rows, _ = _poly_matrix(euler_matrix(G, n))
    dom = 'QQ' if p is None else sympy.GF(p)
    facs, rk = _smith_field(rows, dom)
    nontriv = [f for f in facs if f.degree() > 0]
    # remove powers of t (units of the Laurent ring)
    out = []
    for f in nontriv:
        e = f.as_expr()
        while sympy.rem(e, t, t) == 0 and sympy.degree(e, t) > 0:
            e = sympy.quo(e, t, t)
        if sympy.degree(e, t) > 0:
            out.append(str(sympy.factor(e, modulus=p) if p else sympy.factor(e)))
    return out
