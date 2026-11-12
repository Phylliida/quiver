#!/usr/bin/env python3
"""Is a quiver mutation-acyclic?  Short exact version of mutation_acyclic.py (Algorithm 4' of writeup/acyclicity.tex,
changes of Remark rem:exactimpl).  decide(B) -> ('YES', mutation sequence to an acyclic quiver) or ('NO', None).  Exact
arithmetic: integers, and Z[rho] as integer lists mod the polynomial h of rho.  Every loop provably ends (descent: T(B)
of Theorem explicit; walk: n+1 chambers; window: Lemma window, by a Gelfand bound that ends as rho is strictly dominant),
so decide() always halts.  YES comes with a mutation sequence; NO rests on Theorem D.   Usage:
python3 mutation_acyclic_golf.py '[[0,1,-2],[-1,0,1],[2,-1,0]]'
"""
import sys, ast, heapq
from fractions import Fraction as F
from functools import cmp_to_key
from itertools import count, permutations
from math import comb, isqrt

def mm(A, B): return [[sum(a * b for a, b in zip(r, c)) for c in zip(*B)] for r in A]
def T(A): return [list(r) for r in zip(*A)]
def eye(n): return [[int(i == j) for j in range(n)] for i in range(n)]
def add(a, b, k=1): return [x + k * y for x, y in zip(a, b)]  # a + k b
def sc(k, a): return [k * x for x in a]
def zs(L): return [sum(t) for t in zip(*L)]  # sum of vectors (or of elements of Z[rho])
def tr(p): return tr(p[:-1]) if p and p[-1] == 0 else p
def ev(p, x): return sum(c * x ** i for i, c in enumerate(p))
def pm(a, b): return [sum(a[i] * b[k - i] for i in range(len(a)) if 0 <= k - i < len(b)) for k in range(len(a + b) - 1)]

def qdm(a, b):  # division with remainder in Q[x]; polynomials are coefficient lists, lowest degree first
    a, b = tr([F(x) for x in a]), tr([F(x) for x in b]); q = [F(0)] * max(0, len(a) - len(b) + 1)
    while len(a) >= len(b):
        s = len(a) - len(b); q[s] = c = a[-1] / b[-1]; a = tr([x - c * b[i - s] if i >= s else x for i, x in enumerate(a)])
    return q, a
def qgcd(a, b): return qgcd(b, qdm(a, b)[1]) if tr(b) else tr(a)

def fl(c):  # Faddeev-LeVerrier: f = det(x - c) (lowest degree first) and Bs with adj(x - c) = sum_k x^(n-1-k) Bs[k]
    n = len(c); Bs, f = [eye(n)], [1]
    for k in range(1, n + 1):
        X = mm(c, Bs[-1]); f.append(-sum(X[i][i] for i in range(n)) // k)
        Bs.append([[x + f[-1] * (i == j) for j, x in enumerate(r)] for i, r in enumerate(X)])
    return f[::-1], Bs
def inv(G): f, Bs = fl(G); return [sc(-f[0], r) for r in Bs[-2]]  # G unimodular: G^-1 = -f(0) adj(-G)

def mut(X, k):  # mutation at k of an exchange matrix, or of an extended one [B; C]
    return [[-x if k in (i, j) else x + (abs(r[k]) * X[k][j] + r[k] * abs(X[k][j])) // 2 for j, x in enumerate(r)]
            for i, r in enumerate(X)]
def acyc(B, S=None):
    S = set(range(len(B))) if S is None else S; v = next((v for v in S if all(B[w][v] <= 0 for w in S)), None)
    return not S or v is not None and acyc(B, S - {v})
def comps(B):  # connected components: propagate the least vertex label
    n = len(B); lab = list(range(n))
    for _ in B: lab = [min(lab[j] for j in range(n) if B[i][j] or i == j) for i in range(n)]
    return [[i for i in range(n) if lab[i] == r] for r in sorted(set(lab))]
def cyclo(f):  # all roots of f are roots of unity iff its Graeffe iterates repeat before leaving |f_i| <= C(n, i)
    n, seen = len(f) - 1, set()
    while tuple(f) not in seen and all(abs(x) <= comb(n, i) for i, x in enumerate(f)):
        seen.add(tuple(f)); g = pm(f, [(-1) ** i * x for i, x in enumerate(f)]); f = [(-1) ** n * x for x in g[::2]]
    return tuple(f) in seen

class Rho:  # rho > 1, the only root of the monic squarefree h in [L, H] / 2^k.  Z[rho] = integer lists of length d
    def __init__(s, h, lo, hi):
        s.h, s.d, s.k = h, len(h) - 1, max(lo.denominator, hi.denominator).bit_length() - 1
        s.L, s.H = int(lo * 2 ** s.k), int(hi * 2 ** s.k)
    def lo(s): return F(s.L, 1 << s.k)
    def hi(s): return F(s.H, 1 << s.k)
    def num(s, p, X): return sum(c * X ** i << s.k * (len(p) - 1 - i) for i, c in enumerate(p) if c)
    def refine(s):
        M, s.k, s.L, s.H = s.L + s.H, s.k + 1, 2 * s.L, 2 * s.H
        s.L, s.H = (M, s.H) if (s.num(s.h, M) > 0) == (s.num(s.h, s.L) > 0) else (s.L, M)
    def iv(s, p):  # p(rho) lies in [lo, hi] / D, because p(x) is monotone in each coefficient for x > 0
        P, N = [max(c, 0) for c in p], [min(c, 0) for c in p]
        return s.num(P, s.L) + s.num(N, s.H), s.num(P, s.H) + s.num(N, s.L), 1 << s.k * (len(p) - 1)
    def sign(s, p):  # exact: from 30 refinements on, p(rho) = 0 is tested as a sign change of gcd(p, h)
        for t in count():
            lo, hi, _ = s.iv(p)
            if lo > 0 or hi < 0: return (lo > 0) - (hi < 0)
            if not any(p) or t == 30 and len(g := qgcd(s.h, p)) > 1 and ev(g, s.lo()) * ev(g, s.hi()) < 0: return 0
            s.refine()
    def ab(s, X):  # (lo, hi) enclosing max_i sum_j |X_ij(rho)|, with hi <= 9/8 lo
        while True:
            b = [[s.iv(x) for x in r] for r in X]; hi = max(sum(F(max(-l, h), D) for l, h, D in r) for r in b)
            lo = max(sum(F(max(l, -h, 0), D) for l, h, D in r) for r in b)
            if 8 * (hi - lo) <= lo: return lo, hi
            s.refine()
    def red(s, p):
        p = list(p) + [0] * s.d
        for i in range(len(p) - 1, s.d - 1, -1): p[i - s.d:i] = [x - p[i] * y for x, y in zip(p[i - s.d:i], s.h)]
        return p[:s.d]
    def mul(s, a, b): return s.red(pm(a, b))

def isolate(h):  # Rho for the largest real root of h if it is > 1 (Sturm sequences), else None
    sq = [h, [i * x for i, x in enumerate(h)][1:]]
    while len(sq[-1]) > 1: sq.append([-x for x in qdm(sq[-2], sq[-1])[1]])
    V = lambda x: (lambda v: sum(a * b < 0 for a, b in zip(v, v[1:])))([y for p in sq if (y := ev(p, x))])
    lo, hi = F(1), F(2 ** (1 + max(map(abs, h))).bit_length())
    if V(lo) == V(hi): return None
    while V(lo) - V(hi) > 1 or lo == 1: lo, hi = ((lo + hi) / 2, hi) if V((lo + hi) / 2) > V(hi) else (lo, (lo + hi) / 2)
    return Rho(h, lo, hi)
def schur(R, a):  # Schur-Cohn: all roots of sum_i a_i x^i (a_i in Z[rho]) lie in the open unit disc
    return len(a) < 2 or (R.sign(R.mul(add(a[-1], a[0], -1), add(a[-1], a[0]))) > 0 and
                          schur(R, [add(R.mul(a[-1], a[i + 1]), R.mul(a[0], a[-2 - i]), -1) for i in range(len(a) - 1)]))

class Order:  # one linear order: U, c = -U^-1 U^T, and if rho is strictly dominant, lam_+-, y_+- over Z[rho]
    def __init__(o, B, perm):
        n = o.n = len(B); o.wild, o.gel = False, {}
        o.U = U = [[1 if a == b else -B[perm[a]][perm[b]] if a < b else 0 for b in range(n)] for a in range(n)]
        Ui = inv(U); o.c, o.ci = [sc(-1, r) for r in mm(Ui, T(U))], [sc(-1, r) for r in mm(T(Ui), U)]
        o.S = [add(r, q) for r, q in zip(U, T(U))]; f, Bs = fl(o.c); o.unit = cyclo(f)
        g = qgcd(f, [i * x for i, x in enumerate(f)][1:])  # rho: the largest root of the squarefree part of f
        o.R = R = isolate([int(x) for x in qdm(f, [F(x) / g[-1] for x in g])[0]])
        if not R or not schur(R, [zs(R.red([0] * i + [x]) for i, x in enumerate(f) if i > j) for j in range(n)]): return
        P = [[[R.red([Bd[i][j] for Bd in L]) for j in range(n)] for i in range(n)] for L in (Bs[n - 1::-1], Bs[:n])]
        row = lambda M: next(r for r in M if any(map(R.sign, r)))  # adj(rho^+-1 - c): rank one
        o.lp, o.lm, o.yp, o.ym = row(P[0]), row(P[1]), row(T(P[0])), row(T(P[1]))
        ph = [add(a, b) for a, b in zip(o.lp, o.lm)]  # fix the sign of lam_- by chi_U(x, x) > 0, chi_U(x, -) = lam_+ + lam_-
        q = R.sign(zs(sc(Ui[j][k], R.mul(ph[j], ph[k])) for j in range(n) for k in range(n)))
        o.lm = [sc(q, x) for x in o.lm]; o.wild = q != 0 and all(map(R.sign, o.lp + o.lm))
    def grid(o):  # rationals s_j with s_j^(8(2n+1)) in [rho^(8j-1), rho^(8j+1)]; j <= n suffices (Lemma goods)
        R, K = o.R, 8 * (2 * o.n + 1); yield F(1)
        for j in range(1, o.n + 1):
            while R.hi() ** (8 * j - 1) >= R.lo() ** (8 * j + 1): R.refine()
            a, b, lo, hi = F(1), R.hi(), R.hi() ** (8 * j - 1), R.lo() ** (8 * j + 1)
            while not lo <= (m := (a + b) / 2) ** K <= hi: a, b = (m, b) if m ** K < lo else (a, m)
            yield m
    def descent(o, s, cap):  # greedy height descent towards s lam_+ + lam_-/s: the obtuse basis, or None
        R, n = o.R, o.n; H = [add(sc(s.numerator ** 2, a), b, s.denominator ** 2) for a, b in zip(o.lp, o.lm)]
        g = [R.sign(x) for x in H]; G, H = [sc(x, r) for x, r in zip(g, eye(n))], [sc(x, h) for x, h in zip(g, H)]
        for step in range(cap if all(g) else 0):
            P = mm(mm(G, o.S), T(G))
            cand = [(i, j, g, d) for i in range(n) for j in range(n) if i != j and P[i][j] > 0  # d: decrease of height i
                for hv in [add(H[i], H[j], -P[i][j])] for g in [R.sign(hv)] for d in [add(H[i], hv, -g)] if R.sign(d) > 0]
            if not cand: return G if all(P[i][j] <= 0 for i in range(n) for j in range(n) if i != j) else None
            i, j, g, _ = max(cand, key=cmp_to_key(lambda x, y: R.sign(add(x[3], y[3], -1))))
            if not g: return None
            G[i], H[i] = sc(g, add(G[i], G[j], -P[i][j])), sc(g, add(H[i], H[j], -P[i][j]))
    def gelfand(o, key, M, lam, y):  # th < rho, C with ||M^m - rho^m y lam / lam(y)||_inf <= C th^m for all m >= 0
        if key not in o.gel:
            R, n, Ns, X, r = o.R, o.n, [], eye(o.n), o.R.red([1]); den = zs(map(R.mul, lam, y)); dl = R.ab([[den]])[0]
            for e in count():  # Ns[e] >= ||M^e - rho^e y lam / lam(y)||_inf
                E = [[add(sc(X[i][j], den), R.mul(r, R.mul(y[i], lam[j])), -1) for j in range(n)] for i in range(n)]
                Ns.append(R.ab(E)[1] / dl)
                X, r = mm(M, X), R.mul(r, [0, 1])
                if e & (e - 1) == 0 and e >= 4:  # e = 2^q, and t / 2^64 >= Ns[e]^(1/e)
                    t = -((-Ns[e].numerator << 64 * e) // Ns[e].denominator)
                    for _ in range(e.bit_length() - 1): t = isqrt(t - 1) + 1
                    if R.sign(R.red([-t, 1 << 64])) > 0:
                        th = F(t, 1 << 64); o.gel[key] = th, max(N / th ** j for j, N in enumerate(Ns[:e])); break
        return o.gel[key]
    def certify(o, Gi):  # the window of Lemma window, then C_m = (c^m)^T G^-1 for |m| in it, with the Speyer-Thomas test
        R, U, n, ms, nG = o.R, o.U, o.n, [], max(sum(map(abs, col)) for col in zip(*Gi))  # nG = ||G^-T||_inf
        for key, M, lam, y in ((1, o.c, o.lp, o.yp), (-1, o.ci, o.lm, o.ym)):
            w = [zs(map(sc, col, y)) for col in zip(*Gi)]  # Gamma-coordinates of y
            if not all(map(R.sign, w)): return None
            th, C = o.gelfand(key, M, lam, y); m = 0
            v = min(R.ab([[x]])[0] for x in lam) / R.ab([[zs(map(R.mul, lam, y))]])[1] * min(R.ab([[x]])[0] for x in w)
            while v * (R.lo() / th) ** m <= nG * C: m = 2 * m + 1  # doubling search: m need not be the least
            ms.append(m)
        X = {0: Gi}
        for m in sorted(range(-ms[1], ms[0] + 1), key=abs):  # C_m = c^T C_(m-1) = c^-T C_(m+1)
            if m: X[m] = mm(T(o.c), X[m - 1]) if m > 0 else mm(T(o.ci), X[m + 1])
            e = [1 if min(r) >= 0 < max(r) else -1 if max(r) <= 0 > min(r) else 0 for r in X[m]]
            for g in (1, -1) if 0 not in e else ():
                if all(U[a][b] <= 0 if e[a] == e[b] else g * e[a] > g * e[b] or not U[a][b]
                       for a in range(n) for b in range(a + 1, n)): return [sc(g, r) for r in X[m]]
    def walk(o, G, s):  # axis walk through one period from the descent chamber, certifying in each chamber
        R, n, a, b = o.R, o.n, s.numerator ** 2, s.denominator ** 2
        for _ in range(n + 1):
            Gm = mm(mm(G, o.U), T(G)); Q = [[Gm[j][i] - Gm[i][j] for j in range(n)] for i in range(n)]
            if any(i != j and (Gm[i][j] > 0 or Gm[i][j] * Gm[j][i]) for i in range(n) for j in range(n)) or not acyc(Q) \
                    or len(comps(Q)) > 1: return None  # the Gram matrix is not triangular, or Q_Gamma is not connected
            if C := o.certify(inv(G)): return C
            A, Bv = [zs(map(sc, g, o.lp)) for g in G], [zs(map(sc, g, o.lm)) for g in G]  # lam_+-(gamma_i)
            i = min([i for i in range(n) if R.sign(A[i]) < 0], default=None,  # exit wall: least -Bv_i / A_i with A_i < 0
                    key=cmp_to_key(lambda x, y: R.sign(add(R.mul(Bv[y], A[x]), R.mul(Bv[x], A[y]), -1))))
            if i is None or R.sign(add(sc(b, Bv[i]), R.mul([0, 0, a], A[i]))) >= 0: return None  # end of the period
            p = [r[i] for r in mm(mm(G, o.S), T(G))]  # reflect the basis in gamma_i
            G = [sc(-1, g) if j == i else add(g, G[i], -p[j]) for j, g in enumerate(G)]
def search(X, n, key, ok=lambda Y: True):  # best-first search from X = [B; ...] by mutations to an acyclic B
    seen, heap, tick = {str(X)}, [(0, 0, X, [])], count(1)
    while heap:
        _, _, X, p = heapq.heappop(heap)
        if acyc(X[:n]): return p
        for k in range(n):
            if ok(Y := mut(X, k)) and str(Y) not in seen:
                seen.add(str(Y)); heapq.heappush(heap, (key(Y), next(tick), Y, p + [k]))
def decide1(B):  # connected B: a mutation sequence to an acyclic quiver, or None
    n, beta, unit = len(B), max(map(abs, sum(B, []))), False
    if acyc(B): return []
    for perm in permutations(range(n)):
        o = Order(B, perm); unit |= o.unit
        for s in o.grid() if o.wild else ():  # descent cap (n(1+beta))^(8n^5) = T(B) >= N_* (Theorem explicit)
            if (G := o.descent(s, (n * (1 + beta)) ** (8 * n ** 5))) and (C := o.walk(G, s)):  # path: best first on sum|C|
                return search(B + T([C[perm.index(j)] for j in range(n)]), n, lambda Y: sum(map(abs, sum(Y[n:], []))))
    # finite mutation type [FST]: breadth-first search through the quivers with all |b_ij| <= 2
    return search(B, n, lambda Y: 0, lambda Y: max(map(abs, sum(Y, []))) <= 2) if unit and beta <= 2 else None
def decide(B):
    assert all(B[i][j] == -B[j][i] and type(B[i][j]) is int for i in range(len(B)) for j in range(len(B)))
    ps = [(c, decide1([[B[i][j] for j in c] for i in c])) for c in comps(B)]  # componentwise
    return ('NO', None) if any(p is None for c, p in ps) else ('YES', [c[k] for c, p in ps for k in p])

if __name__ == '__main__':
    B = ast.literal_eval(sys.argv[1]); ans, seq = decide(B); print(ans)
    for k in seq or []: B = mut(B, k)
    if seq is not None: print('mutation sequence (0-based):', seq, '\nacyclic quiver reached:', B)
