"""Coordinator sanity check (NOT a proof) of agent SC's mutation-invariance identities (docs/formalization-survey/sc/MI.md).

Model: lattice N = Z^r, skew form w(a,b) = a^T W b, Lie algebra spanned by z^n (n in N+_s), [z^a,z^b] = w(a,b) z^{a+b}.
Faithful truncated representation on y^b x_j (b in N+_s or 0, s-degree <= D, j = 1..r):
  z^a . (y^b x_j) = (w(a,b) + a_j) y^{a+b} x_j.
All arithmetic modulo a prime P (identities over Q with small denominators must hold mod P).
Group elements are represented by their logs (dict n -> coeff mod P); products via unipotent matrices.
"""
import itertools, sys
import numpy as np

P = 33554393  # prime < 2^25 (int64 matmul safe for dims <= ~8000)


def inv(a):
    return pow(int(a) % P, P - 2, P)


class Seed:
    def __init__(self, W, E, D):
        self.W = np.array(W, dtype=np.int64)
        self.E = np.array(E, dtype=np.int64)          # columns = basis vectors e_i (standard coords)
        self.r = self.E.shape[0]
        self.D = D
        Ef = np.array(E, dtype=float)
        self.Einv = np.rint(np.linalg.inv(Ef)).astype(np.int64)
        assert (self.E @ self.Einv == np.eye(self.r, dtype=np.int64)).all()
        self.mons = []
        for c in itertools.product(range(D + 1), repeat=self.r):
            if 1 <= sum(c) <= D:
                self.mons.append(tuple(int(x) for x in self.E @ np.array(c)))
        self.mons.sort(key=self.deg)
        self.basis = [(0,) * self.r] + self.mons
        self.idx = {b: i for i, b in enumerate(self.basis)}
        self.nb = len(self.basis)
        self.dim = self.nb * self.r

    def coords(self, n):
        return tuple(int(x) for x in self.Einv @ np.array(n))

    def deg(self, n):
        return sum(self.coords(n))

    def inside(self, n):
        c = self.coords(n)
        return all(x >= 0 for x in c) and 1 <= sum(c) <= self.D

    def w(self, a, b):
        return int(np.array(a) @ self.W @ np.array(b))

    def mat(self, L):
        M = np.zeros((self.dim, self.dim), dtype=np.int64)
        for a, c in L.items():
            if c % P == 0 or a not in self.idx:
                continue
            for b in self.basis:
                ab = tuple(x + y for x, y in zip(a, b))
                if ab not in self.idx:
                    continue
                for j in range(self.r):
                    coef = (self.w(a, b) + a[j]) % P
                    if coef:
                        M[j * self.nb + self.idx[ab], j * self.nb + self.idx[b]] = (M[j * self.nb + self.idx[ab], j * self.nb + self.idx[b]] + c * coef) % P
        return M

    def mm(self, A, B):
        return (A @ B) % P

    def expm(self, M):
        R = np.eye(self.dim, dtype=np.int64); T = np.eye(self.dim, dtype=np.int64)
        for k in range(1, self.D + 1):
            T = self.mm(T, M) * inv(k) % P
            R = (R + T) % P
        return R

    def logm(self, T):
        N = (T - np.eye(self.dim, dtype=np.int64)) % P
        R = np.zeros_like(N); Pk = np.eye(self.dim, dtype=np.int64)
        for k in range(1, self.D + 1):
            Pk = self.mm(Pk, N)
            R = (R + (1 if k % 2 else P - 1) * Pk % P * inv(k)) % P
        return R

    def read(self, M):
        L = {}
        for a in self.mons:
            j = next(j for j in range(self.r) if a[j] != 0)
            v = M[j * self.nb + self.idx[a], j * self.nb + 0] * inv(a[j]) % P
            if v:
                L[a] = int(v)
        return L

    def prod(self, *Ls):
        T = np.eye(self.dim, dtype=np.int64)
        for L in Ls:
            T = self.mm(T, self.expm(self.mat(L)))
        return self.read(self.logm(T))

    def Psi(self, n):
        L = {}
        j = 1
        while True:
            m = tuple(j * x for x in n)
            if not self.inside(m):
                break
            L[m] = (1 if j % 2 else P - 1) * inv(j * j) % P
            j += 1
        return L

    def decomp(self, L, z):
        """g = g_+ g_0 g_- at functional z (vector); returns logs (Lp, L0, Lm)."""
        Lp, L0, Lm = {}, {}, {}
        for d in range(1, self.D + 1):
            cur = self.prod(Lp, L0, Lm)
            for a in self.mons:
                if self.deg(a) != d:
                    continue
                delta = (L.get(a, 0) - cur.get(a, 0)) % P
                if delta:
                    zv = float(np.dot(z, a))
                    tgt = Lp if zv > 1e-12 else (Lm if zv < -1e-12 else L0)
                    tgt[a] = delta
        return Lp, L0, Lm

    def psi(self, L, n):
        zn = [self.w(e, n) for e in np.eye(self.r, dtype=np.int64)]   # z(m) = w(m, n)
        _, L0, _ = self.decomp(L, zn)
        return {m: c for m, c in L0.items() if is_mult(m, n)}

    def csd(self):
        L = {}
        basisvecs = [tuple(int(x) for x in self.E[:, i]) for i in range(self.r)]
        for d in range(1, self.D + 1):
            corr = {}
            for m in self.mons:
                if self.deg(m) != d:
                    continue
                n, j = primitive(m)
                zn = [self.w(e, n) for e in np.eye(self.r, dtype=np.int64)]
                key = tuple(zn)
                if key not in corr:
                    corr[key] = self.decomp(L, zn)[1]
                c = corr[key].get(m, 0)
                t = ((1 if j % 2 else P - 1) * inv(j * j) % P) if n in basisvecs else 0
                v = (t - c) % P
                if v:
                    L[m] = v
        return L


def primitive(m):
    from math import gcd
    g = 0
    for x in m:
        g = gcd(g, abs(x))
    return tuple(x // g for x in m), g


def is_mult(m, n):
    pm, _ = primitive(m)
    return pm == tuple(n)


def neg(L):
    return {a: (P - c) % P for a, c in L.items() if c % P}


def compare(L1, L2, mons):
    bad = []
    for a in mons:
        if (L1.get(a, 0) - L2.get(a, 0)) % P:
            bad.append(a)
    return bad


def run(W, k, D):
    r = len(W)
    E = np.eye(r, dtype=np.int64)
    s = Seed(W, E, D)
    ek = tuple(int(x) for x in E[:, k])
    alpha = lambda n: s.w(ek, n)
    Ep = E.copy()
    for i in range(r):
        if i == k:
            Ep[:, i] = -E[:, k]
        else:
            Ep[:, i] = E[:, i] + max(alpha(tuple(E[:, i])), 0) * E[:, k]
    sp = Seed(W, Ep, D)
    epk = tuple(int(x) for x in Ep[:, k])
    gs = s.csd(); gsp = sp.csd()
    out = {}
    # sanity: psi conditions hold by construction; report support size
    out['supp g_s'] = len(gs)
    # (1) CT: A_s = g_s Psi[e_k]^-1 has no multiples of e_k
    As = s.prod(gs, neg(s.Psi(ek)))
    A = s.prod(neg(s.Psi(ek)), gs)
    out['(1) A_s has e_k multiples'] = [a for a in As if is_mult(a, ek)]
    # (2) psi_n(A) = psi_n(g_s) if alpha(n) >= 0 ; psi_n(A_s) = psi_n(g_s) if alpha(n) <= 0
    bad2 = []
    for m in s.mons:
        n, j = primitive(m)
        if j != 1 or n == ek:
            continue
        pg = s.psi(gs, n)
        if alpha(n) >= 0 and compare(s.psi(A, n), pg, s.mons):
            bad2.append(('A', n))
        if alpha(n) <= 0 and compare(s.psi(As, n), pg, s.mons):
            bad2.append(('A_s', n))
    out['(2) failures'] = bad2
    # (3) support of log A / log A_s by level (level = sum of s-coords except k)
    def levels(L):
        res = {}
        for a in L:
            c = s.coords(a); lev = sum(c) - c[k]
            res.setdefault(lev, []).append(c[k])
        return {lev: sorted(v) for lev, v in sorted(res.items())}
    out['(3) log A_s: level -> e_k-coords present'] = levels(As)
    # (4) main identity: log(g_s Psi[e_k]^-1) == log(Psi[e'_k]^-1 g_s')
    R = sp.prod(neg(sp.Psi(epk)), gsp)
    common = [a for a in s.mons if sp.inside(a)]
    out['(4) mismatches on common monomials'] = compare(As, R, common)
    out['(4) LHS nonzero outside s-cone-of-RHS (exact region)'] = [a for a in As if not sp.inside(a) and sp.deg(a) >= 1 and all(x >= 0 for x in sp.coords(a))]
    out['(4) LHS nonzero outside N+_{s\'}'] = [a for a in As if any(x < 0 for x in sp.coords(a))]
    out['(4) RHS nonzero outside N+_s'] = [a for a in R if any(x < 0 for x in s.coords(a))]
    out['(4) #common compared'] = len(common)
    # (5) companion: S^(log(Psi[e_k]^-1 g_s)) == log(g_s' Psi[e'_k]^-1)
    S = lambda n: tuple(x + alpha(n) * y for x, y in zip(n, ek))
    SA = {S(a): c for a, c in A.items()}
    R5 = sp.prod(gsp, neg(sp.Psi(epk)))
    common5 = [a for a in sp.mons if any(S(b) == a for b in s.mons)]
    out['(5) mismatches'] = compare(SA, R5, common5)
    out['(5) #compared'] = len(common5)
    # (6) W-transport at a few functionals
    bad6 = []
    import random
    rnd = random.Random(1)
    for _ in range(6):
        z = [rnd.randint(-5, 5) + 0.5 for _ in range(r)]
        Ws = s.decomp(gs, z)[1]
        if np.dot(z, ek) < 0:
            Wsp = sp.decomp(gsp, z)[1]
            cm = [a for a in s.mons if sp.inside(a)]
            if compare(Ws, Wsp, cm):
                bad6.append(('neg', z, compare(Ws, Wsp, cm)[:3]))
        else:
            # W_{s'}(z o S^{-1}) == S^ W_s(z); z o S^{-1}: (zS^{-1})(m) = z(S^{-1} m), S^{-1}(m) = m - alpha(m) e_k
            Sinv = lambda m: tuple(x - alpha(m) * y for x, y in zip(m, ek))
            zz = [float(np.dot(z, Sinv(tuple(int(t) for t in e)))) for e in np.eye(r, dtype=np.int64)]
            Wsp = sp.decomp(gsp, zz)[1]
            SW = {S(a): c for a, c in Ws.items()}
            cm = [a for a in sp.mons if any(S(b) == a for b in s.mons)]
            if compare(SW, Wsp, cm):
                bad6.append(('pos', z, compare(SW, Wsp, cm)[:3]))
    out['(6) failures'] = bad6
    return out


if __name__ == '__main__':
    D = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    for b in [1, 2, 3]:
        for k in [0, 1]:
            W = [[0, b], [-b, 0]]
            print(f'=== rank 2, b={b}, mutate at k={k}, D={D}')
            for key, v in run(W, k, D).items():
                print('  ', key, ':', v if not isinstance(v, list) or len(v) < 12 else (v[:12], '...', len(v)))
            sys.stdout.flush()
