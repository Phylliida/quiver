"""Closed-form action of an affine parabolic W_J (J connected, A_J simply-laced affine: A~_k, D~_k, E~_6,7,8)
on numbers-game positions and heights, and alcove location.  Exact (Fractions / Python integers).

Conventions.  Positions of a vector v are P_l = (v, alpha_l), l = 0..r-1 (all r nodes of the ambient GCM A).
s_j acts on positions by P -> P - P_j A[j].  delta = sum_{j in J} c_j alpha_j (c primitive, positive), j0 in J a
node with c_{j0} = 1, J0 = J - {j0} (finite type), A0 = A[J0,J0].  For b in the root lattice of J0 the translation
t_b(v) = v + (v,delta) b - ((v,b) + (b,b)(v,delta)/2) delta   (Kac, Infinite-dim. Lie algebras, (6.5.2)),
valid in any realization (it is a product of reflections).  An element u of W_J is stored as (b, word) meaning
u = t_b s_{word[0]} s_{word[1]} ... s_{word[-1]}; then u^{-1} = s_{word[-1]} ... s_{word[0]} t_{-b}.

locate(mu): for a vector lam with positions mu and (lam, delta) < 0 returns u with u^{-1} lam in
C_J = {(., alpha_j) <= 0, j in J} (the alcove of the normalised point lam/(-(lam,delta))).
"""
from fractions import Fraction as Fr
from itertools import combinations


def solve_fr(M, b):
    n = len(M)
    R = [[Fr(M[i][j]) for j in range(n)] + [Fr(b[i])] for i in range(n)]
    for c in range(n):
        piv = next(i for i in range(c, n) if R[i][c] != 0)
        R[c], R[piv] = R[piv], R[c]
        for i in range(n):
            if i != c and R[i][c] != 0:
                f = R[i][c] / R[c][c]
                R[i] = [R[i][k] - f * R[c][k] for k in range(n + 1)]
    return [R[i][n] / R[i][i] for i in range(n)]


def null_vector(B):
    """primitive positive integer vector c with B c = 0 for a connected affine matrix B (corank 1)."""
    from math import gcd
    n = len(B)
    # fix c_0 = 1 and solve the remaining equations of rows 1..n-1 restricted (rank n-1)
    sub = [[B[i][j] for j in range(1, n)] for i in range(1, n)]
    rhs = [-B[i][0] for i in range(1, n)]
    x = solve_fr(sub, rhs)
    c = [Fr(1)] + x
    den = 1
    for t in c:
        den = den * t.denominator // gcd(den, t.denominator)
    ci = [int(t * den) for t in c]
    g = 0
    for t in ci:
        g = gcd(g, t)
    ci = [t // g for t in ci]
    if ci[0] < 0:
        ci = [-t for t in ci]
    assert all(t > 0 for t in ci), ci
    assert all(sum(B[i][j] * ci[j] for j in range(n)) == 0 for i in range(n))
    return ci


class AffineBlock:
    def __init__(self, A, J):
        self.A = A
        self.r = len(A)
        self.J = list(J)
        B = [[A[i][j] for j in self.J] for i in self.J]
        c = null_vector(B)
        self.c = {j: c[k] for k, j in enumerate(self.J)}
        self.j0 = next(j for j in self.J if self.c[j] == 1)
        self.J0 = [j for j in self.J if j != self.j0]
        self.A0 = [[A[i][j] for j in self.J0] for i in self.J0]
        n0 = len(self.J0)
        # positive roots of the finite system J0 (coefficient vectors indexed like J0), simply-laced closure
        simple = [tuple(int(k == i) for k in range(n0)) for i in range(n0)]
        roots = set(simple)
        frontier = list(simple)
        while frontier:
            new = []
            for a in frontier:
                for i in range(n0):
                    pr = sum(a[k] * self.A0[k][i] for k in range(n0))
                    if pr == -1:
                        b = tuple(a[k] + (k == i) for k in range(n0))
                        if b not in roots:
                            roots.add(b)
                            new.append(b)
            frontier = new
        self.pos_roots = sorted(roots)
        self.A0inv_cols = None

    # ---------- group action ----------
    def apply(self, u, P, extra=None):
        """positions of u^{-1} v for v with positions P (list over all r nodes).  If extra is given (a list of root
        coordinates, the increment accumulated so far), also return the increment of u^{-1} v - v in root
        coordinates (length r list) added to extra."""
        b, word = u
        A, r, c = self.A, self.r, self.c
        P = list(P)
        inc = list(extra) if extra is not None else None
        if any(b):
            vd = sum(c[j] * P[j] for j in self.J)                      # (v, delta)
            vb = sum(bk * P[j] for bk, j in zip(b, self.J0))            # (v, b)
            bb = 0
            for k1, j1 in enumerate(self.J0):
                if b[k1]:
                    for k2, j2 in enumerate(self.J0):
                        bb += b[k1] * A[j1][j2] * b[k2]
            assert bb % 2 == 0
            coef_delta = vb - (bb // 2) * vd                           # t_{-b} v = v - vd*b + coef_delta*delta
            D = [0] * r
            for bk, j in zip(b, self.J0):
                D[j] -= vd * bk
            for j in self.J:
                D[j] += coef_delta * c[j]
            # positions of D
            for l in range(r):
                s = 0
                for j in self.J:
                    if D[j]:
                        s += D[j] * A[j][l]
                P[l] += s
            if inc is not None:
                for j in self.J:
                    inc[j] += D[j]
        for j in word:
            pj = P[j]
            if pj:
                Aj = A[j]
                for l in range(r):
                    if Aj[l]:
                        P[l] -= pj * Aj[l]
                if inc is not None:
                    inc[j] -= pj
        return (P, inc) if inc is not None else P

    def level(self, mu):
        return sum(self.c[j] * mu[j] for j in self.J)

    def locate(self, mu):
        """u with u^{-1} lam in C_J, for lam with positions mu (Fractions ok) and (lam, delta) < 0; else None."""
        m = self.level(mu)
        if m >= 0:
            return None
        nu = [Fr(mu[j]) / (-m) for j in self.J0]
        y = solve_fr(self.A0, nu)                                      # finite part in root coordinates
        n0 = len(self.J0)
        b = [-int(round(t)) for t in y]
        x = [y[k] + b[k] for k in range(n0)]

        def pair(x, a):
            return sum(a[i] * sum(self.A0[i][k] * x[k] for k in range(n0)) for i in range(n0))
        changed = True
        while changed:
            changed = False
            for a in self.pos_roots:
                pr = pair(x, a)
                if pr > 1:
                    x = [x[k] - a[k] for k in range(n0)]
                    b = [b[k] - a[k] for k in range(n0)]
                    changed = True
                elif pr < -1:
                    x = [x[k] + a[k] for k in range(n0)]
                    b = [b[k] + a[k] for k in range(n0)]
                    changed = True
        nup = [sum(self.A0[i][k] * x[k] for k in range(n0)) for i in range(n0)]
        word = []
        while True:
            i = next((i for i in range(n0) if nup[i] > 0), None)
            if i is None:
                break
            word.append(self.J0[i])
            v = nup[i]
            nup = [nup[k] - v * self.A0[i][k] for k in range(n0)]
        # u^{-1} = s_{word[-1]} ... s_{word[0]} t_{-b}  ->  u = t_b s_{word[0]} ... s_{word[-1]}
        return (b, word)

    def crossings(self, mu):
        """number of J-walls separating C (current chamber, alcove A_0 of the current frame) from the chamber of
        the generic vector lam with positions mu (= length of the located element)."""
        m = self.level(mu)
        nu = [Fr(mu[j]) / (-m) for j in self.J0]
        tot = 0
        for a in self.pos_roots:
            s = sum(ak * nk for ak, nk in zip(a, nu))
            if s > 0:
                tot += (s.numerator // s.denominator) + 1
            else:
                tot += ((-s).numerator // (-s).denominator)
        return tot


def connected(B):
    n = len(B)
    seen = {0}
    st = [0]
    while st:
        i = st.pop()
        for j in range(n):
            if B[i][j] and j not in seen:
                seen.add(j)
                st.append(j)
    return len(seen) == n


def affine_components(A):
    """all connected J (|J| >= 2) with A_J of affine type (psd, corank 1)."""
    import sys
    sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/ugr/code')
    from slpr import inertia
    r = len(A)
    out = []
    for s in range(2, r + 1):
        for J in combinations(range(r), s):
            B = [[A[i][j] for j in J] for i in J]
            if connected(B) and inertia(B)[1] == 0 and inertia(B)[2] == 1:
                out.append(J)
    return out
