#!/usr/bin/env python3
"""Is a quiver mutation-acyclic?  A short exact version of mutation_acyclic.py.

decide(B) -> ('YES', mutation sequence to an acyclic quiver) or ('NO', None).  B: skew-symmetric integer matrix.
Algorithm 4' of writeup/acyclicity.tex with the changes of Remark rem:exactimpl.  Exact arithmetic only: integers,
and Z[rho] as integer polynomials modulo the defining polynomial h of rho.  Every loop is bounded (descent: T(B) of
Theorem explicit; walk: n+1 chambers; window: Lemma window, with a Gelfand bound that halts because rho is strictly
dominant), so decide() always halts.  YES comes with an explicit mutation sequence; NO rests on Theorem D.
Usage: python3 mutation_acyclic_golf.py '[[0,1,-2],[-1,0,1],[2,-1,0]]'   or the upper triangle '[1,-2,1]'.
"""
import sys, ast, heapq
from collections import deque
from fractions import Fraction as F
from functools import cmp_to_key
from itertools import count, permutations
from math import comb, isqrt

def mm(A, B): return [[sum(a * b for a, b in zip(r, c)) for c in zip(*B)] for r in A]
def T(A): return [list(r) for r in zip(*A)]
def neg(A): return [[-x for x in r] for r in A]
def eye(n): return [[int(i == j) for j in range(n)] for i in range(n)]
def add(a, b): return [x + y for x, y in zip(a, b)]
def sub(a, b): return [x - y for x, y in zip(a, b)]
def sc(k, a): return [k * x for x in a]
def zs(L): return [sum(t) for t in zip(*L)]                  # sum of a list of Z[rho] elements
def lin(v, P): return zs([sc(c, p) for c, p in zip(v, P)])   # sum_k v_k P_k
def tr(p): return tr(p[:-1]) if p and p[-1] == 0 else p
def ev(p, x): return sum(c * x ** i for i, c in enumerate(p))
def pm(a, b): return [sum(a[i] * b[k - i] for i in range(max(0, k - len(b) + 1), min(k + 1, len(a)))) for k in range(len(a) + len(b) - 1)]

def qdm(a, b):  # polynomial division with remainder over Q (coefficient lists, lowest degree first)
    a, b = tr([F(x) for x in a]), tr([F(x) for x in b]); q = [F(0)] * max(0, len(a) - len(b) + 1)
    while len(a) >= len(b):
        s = len(a) - len(b); q[s] = c = a[-1] / b[-1]; a = tr([x - c * b[i - s] if i >= s else x for i, x in enumerate(a)])
    return q, a

def qgcd(a, b):
    while tr(b): a, b = b, qdm(a, b)[1]
    return tr(a)

def inv(G):  # inverse of a unimodular integer matrix
    n = len(G); A = [[F(x) for x in r] + [F(i == j) for j in range(n)] for i, r in enumerate(G)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c]); A[c], A[p] = A[p], A[c]; A[c] = [x / A[c][c] for x in A[c]]
        for r in range(n):
            if r != c: A[r] = [x - A[r][c] * y for x, y in zip(A[r], A[c])]
    return [[int(x) for x in r[n:]] for r in A]

def mut(X, k):  # mutation at k of an exchange matrix, or of an extended one [B; C]
    return [[-x if k in (i, j) else x + (abs(r[k]) * X[k][j] + r[k] * abs(X[k][j])) // 2 for j, x in enumerate(r)] for i, r in enumerate(X)]

def acyc(B):
    S = set(range(len(B)))
    while S:
        v = next((v for v in S if all(B[w][v] <= 0 for w in S)), None)
        if v is None: return False
        S.discard(v)
    return True

def comps(B):
    left, out = set(range(len(B))), []
    while left:
        c, st = set(), [min(left)]
        while st: i = st.pop(); c.add(i); st += [j for j in left - c if B[i][j]]
        left -= c; out.append(sorted(c))
    return out

def cyclo(f):  # all roots of the monic f (f(0) != 0) are roots of unity: Graeffe iterates repeat (Kronecker)
    n, seen = len(f) - 1, set()
    while tuple(f) not in seen:
        if any(abs(x) > comb(n, i) for i, x in enumerate(f)): return False
        seen.add(tuple(f)); g = pm(f, [(-1) ** i * x for i, x in enumerate(f)]); f = [(-1) ** n * g[2 * i] for i in range(n + 1)]
    return True

class Rho:
    """rho > 1, the only root of the monic squarefree h in [L/2^k, H/2^k].  Z[rho]: integer lists of length d."""
    def __init__(s, h, lo, hi):
        s.h, s.d, s.k = h, len(h) - 1, max(lo.denominator, hi.denominator).bit_length() - 1
        s.L, s.H = int(lo * 2 ** s.k), int(hi * 2 ** s.k)
    def lo(s): return F(s.L, 1 << s.k)
    def hi(s): return F(s.H, 1 << s.k)
    def num(s, p, X): return sum(c * X ** i << s.k * (len(p) - 1 - i) for i, c in enumerate(p) if c)
    def refine(s):
        M = s.L + s.H; s.k += 1; s.L *= 2; s.H *= 2
        if (s.num(s.h, M) > 0) == (s.num(s.h, s.L) > 0): s.L = M
        else: s.H = M
    def iv(s, p):  # p(rho) lies in [lo, hi] / D: p(x) is monotone in each coefficient for x > 0
        P, N = [max(c, 0) for c in p], [min(c, 0) for c in p]
        return s.num(P, s.L) + s.num(N, s.H), s.num(P, s.H) + s.num(N, s.L), 1 << s.k * (len(p) - 1)
    def sign(s, p):
        for t in count():
            if not any(p): return 0
            lo, hi, _ = s.iv(p)
            if lo > 0 or hi < 0: return 1 if lo > 0 else -1
            if t == 30:  # exact zero test: p(rho) = 0 iff gcd(p, h) changes sign on the interval
                g = qgcd(s.h, p)
                if len(g) > 1 and ev(g, s.lo()) * ev(g, s.hi()) < 0: return 0
            s.refine()
    def ab(s, X):  # (lo, hi) enclosing max_i sum_j |X_ij(rho)|, with hi <= 9/8 lo
        while True:
            b = [[s.iv(x) for x in r] for r in X]
            hi = max(sum(F(max(-l, h), D) for l, h, D in r) for r in b)
            lo = max(sum(F(max(l, -h, 0), D) for l, h, D in r) for r in b)
            if 8 * (hi - lo) <= lo: return lo, hi
            s.refine()
    def red(s, p):
        p = list(p) + [0] * s.d
        for i in range(len(p) - 1, s.d - 1, -1):
            for j in range(s.d): p[i - s.d + j] -= p[i] * s.h[j]
        return p[:s.d]
    def mul(s, a, b): return s.red(pm(a, b))

def isolate(h):  # Rho for the largest real root of h if it is > 1 (Sturm sequences), else None
    sq = [h, [i * x for i, x in enumerate(h)][1:]]
    while len(sq[-1]) > 1: sq.append([-x for x in qdm(sq[-2], sq[-1])[1]])
    V = lambda x: (lambda v: sum(a * b < 0 for a, b in zip(v, v[1:])))([y for y in (ev(p, x) for p in sq) if y])
    lo, hi = F(1), F(2 ** (1 + max(map(abs, h))).bit_length())
    if V(lo) == V(hi): return None
    while V(lo) - V(hi) > 1 or lo == 1:
        mid = (lo + hi) / 2
        if V(mid) > V(hi): lo = mid
        else: hi = mid
    return Rho(h, lo, hi)

def dominant(R, f):  # Schur-Cohn: all roots of f(rho x)/(x - 1) lie in the open unit disc
    Fs = [R.red([0] * i + [x]) for i, x in enumerate(f)]; a = [Fs[-1]]
    for x in reversed(Fs[1:-1]): a.insert(0, add(x, a[0]))
    while len(a) > 1:
        if R.sign(R.mul(sub(a[-1], a[0]), add(a[-1], a[0]))) <= 0: return False
        a = [sub(R.mul(a[-1], a[i + 1]), R.mul(a[0], a[-2 - i])) for i in range(len(a) - 1)]
    return True

class Order:
    """Spectral data of one linear order: U, c = -U^-1 U^T, and if rho is strictly dominant, lam_+-, y_+- in Z[rho]."""
    def __init__(o, B, perm):
        n = o.n = len(B); o.wild, o.gel = False, {}
        o.U = U = [[1 if a == b else -B[perm[a]][perm[b]] if a < b else 0 for b in range(n)] for a in range(n)]
        Ui = inv(U); o.c, o.ci, o.S = neg(mm(Ui, T(U))), neg(mm(T(Ui), U)), [[U[i][j] + U[j][i] for j in range(n)] for i in range(n)]
        Bs, f = [eye(n)], [1]  # Faddeev-LeVerrier: f = det(x - c), adj(x - c) = sum_k x^(n-1-k) Bs[k]
        for k in range(1, n + 1):
            X = mm(o.c, Bs[-1]); f.append(-sum(X[i][i] for i in range(n)) // k)
            Bs.append([[x + f[-1] * (i == j) for j, x in enumerate(r)] for i, r in enumerate(X)])
        f = f[::-1]; o.unit = cyclo(f); g = qgcd(f, [i * x for i, x in enumerate(f)][1:])
        o.R = R = isolate([int(x) for x in qdm(f, [x / g[-1] for x in g])[0]])
        if not R or not dominant(R, f): return
        P = [[[R.red([Bs[n - 1 - d][i][j] for d in range(n)]) for j in range(n)] for i in range(n)],
             [[R.red([Bs[d][i][j] for d in range(n)]) for j in range(n)] for i in range(n)]]  # adj(rho^+-1 - c)
        row = lambda M: next(r for r in M if any(R.sign(x) for x in r))
        o.lp, o.lm, o.yp, o.ym = row(P[0]), row(P[1]), row(T(P[0])), row(T(P[1]))
        ph = [add(a, b) for a, b in zip(o.lp, o.lm)]
        q = R.sign(zs([sc(Ui[j][k], R.mul(ph[j], ph[k])) for j in range(n) for k in range(n)]))
        if q < 0: o.lm = [sc(-1, x) for x in o.lm]
        o.wild = q != 0

    def grid(o):  # rationals s_j with s_j^(8(2n+1)) in [rho^(8j-1), rho^(8j+1)]; j <= n suffices (Lemma goods)
        R, K, out = o.R, 8 * (2 * o.n + 1), [F(1)]
        for j in range(1, o.n + 1):
            while R.hi() ** (8 * j - 1) >= R.lo() ** (8 * j + 1): R.refine()
            a, b, lo, hi = F(1), R.hi(), R.hi() ** (8 * j - 1), R.lo() ** (8 * j + 1)
            while not lo <= ((a + b) / 2) ** K <= hi: a, b = ((a + b) / 2, b) if ((a + b) / 2) ** K < lo else (a, (a + b) / 2)
            out.append((a + b) / 2)
        return out

    def descent(o, s, cap):  # greedy height descent towards s lam_+ + lam_-/s; the obtuse basis, or None
        R, n, G = o.R, o.n, eye(o.n); H = [add(sc(s.numerator ** 2, a), sc(s.denominator ** 2, b)) for a, b in zip(o.lp, o.lm)]
        for i in range(n):
            g = R.sign(H[i]); G[i], H[i] = sc(g, G[i]), sc(g, H[i])
            if not g: return None
        for step in range(cap):
            P = mm(mm(G, o.S), T(G))
            cand = [(i, j, P[i][j]) for i in range(n) for j in range(n) if i != j and P[i][j] > 0 and R.sign(sub(sc(2, H[i]), sc(P[i][j], H[j]))) > 0]
            if not cand: return G if all(P[i][j] <= 0 for i in range(n) for j in range(n) if i != j) else None
            dec = lambda i, j, a: (lambda x, y: x if R.sign(sub(y, x)) >= 0 else y)(sc(a, H[j]), sub(sc(2, H[i]), sc(a, H[j])))
            i, j, a = max([(t, dec(*t)) for t in cand], key=cmp_to_key(lambda x, y: R.sign(sub(x[1], y[1]))))[0]
            v, hv = [x - a * y for x, y in zip(G[i], G[j])], sub(H[i], sc(a, H[j])); g = R.sign(hv)
            if not g: return None
            G[i], H[i] = sc(g, v), sc(g, hv)
        return None

    def gelfand(o, key, M, lam, y):  # th < rho and C with ||M^m - rho^m y lam/(lam y)||_inf <= C th^m for m >= 0
        if key in o.gel: return o.gel[key]
        R, n = o.R, o.n; den = zs([R.mul(a, b) for a, b in zip(lam, y)]); Ns, X, r = [], eye(n), R.red([1])
        for e in count():
            E = [[sub(sc(X[i][j], den), R.mul(r, R.mul(y[i], lam[j]))) for j in range(n)] for i in range(n)]
            Ns.append(R.ab(E)[1] / R.ab([[den]])[0]); X, r = mm(M, X), R.mul(r, [0, 1])
            if e and e & (e - 1) == 0:  # e = 2^q: t / 2^64 >= Ns[e]^(1/e)
                t = -((-Ns[e].numerator << 64 * e) // Ns[e].denominator)
                for _ in range(e.bit_length() - 1): t = isqrt(t - 1) + 1
                if R.sign(R.red([-t, 1 << 64])) > 0:
                    th = F(t, 1 << 64); o.gel[key] = th, max(N / th ** j for j, N in enumerate(Ns[:e]))
                    return o.gel[key]

    def window(o, Gi):  # (m+, m-): the sign patterns of C_m are constant for m >= m+ and for m <= -m- (Lemma window)
        R, out, nG = o.R, [], max(sum(map(abs, col)) for col in zip(*Gi))
        for key, M, lam, y in ((1, o.c, o.lp, o.yp), (-1, o.ci, o.lm, o.ym)):
            w = [lin(col, y) for col in zip(*Gi)]  # Gamma-coordinates of y
            if any(R.sign(x) == 0 for x in w + lam): return None
            th, C = o.gelfand(key, M, lam, y); den = R.ab([[zs([R.mul(a, b) for a, b in zip(lam, y)])]])[1]
            v, m = min(R.ab([[x]])[0] for x in lam) / den * min(R.ab([[x]])[0] for x in w), 0
            while v <= nG * C: v, m = v * R.lo() / th, m + 1
            out.append(m)
        return out

    def certify(o, Gi, mp, mn):  # some C_m = (c^m)^T G^-1, |m| in the window, passing the Speyer-Thomas test
        U, n, Xp, Xn = o.U, o.n, Gi, Gi
        for m in range(max(mp, mn) + 1):
            for X, ok in ((Xp, m <= mp), (Xn, 0 < m <= mn)):
                e = [1 if min(r) >= 0 < max(r) else -1 if max(r) <= 0 > min(r) else 0 for r in X]
                for g in (1, -1):
                    if ok and 0 not in e and all(U[a][b] <= 0 if e[a] == e[b] else g * e[a] > g * e[b] or not U[a][b]
                                                 for a in range(n) for b in range(a + 1, n)): return [sc(g, r) for r in X]
            Xp, Xn = mm(T(o.c), Xp), mm(T(o.ci), Xn)

    def walk(o, G, s):  # axis walk through one period from the descent chamber, certifying in each chamber
        R, n, a, b = o.R, o.n, s.numerator ** 2, s.denominator ** 2
        for _ in range(n + 1):
            Gm = mm(mm(G, o.U), T(G)); Q = [[Gm[j][i] - Gm[i][j] for j in range(n)] for i in range(n)]
            if any(i != j and (Gm[i][j] > 0 or Gm[i][j] * Gm[j][i]) for i in range(n) for j in range(n)) or not acyc(Q) or len(comps(Q)) > 1: return None
            Gi = inv(G); w = o.window(Gi); C = w and o.certify(Gi, *w)
            if not w or C: return C
            A, Bv = [lin(g, o.lp) for g in G], [lin(g, o.lm) for g in G]
            cs = [i for i in range(n) if R.sign(A[i]) < 0]  # exit wall: least -Bv_i / A_i among A_i < 0
            if not cs: return None
            i = min(cs, key=cmp_to_key(lambda x, y: R.sign(sub(R.mul(Bv[y], A[x]), R.mul(Bv[x], A[y])))))
            if R.sign(add(sc(b, Bv[i]), sc(a, R.mul([0, 0, 1], A[i])))) >= 0: return None  # end of the period
            p = [sum(x * y for x, y in zip(r, G[i])) for r in mm(G, o.S)]
            G = [sc(-1, g) if j == i else [x - p[j] * y for x, y in zip(g, G[i])] for j, g in enumerate(G)]

def path(B, perm, C):  # best-first search on sum |C| from the certified seed [B; C] to an acyclic quiver
    n = len(B); X = [r[:] for r in B] + [[C[perm.index(j)][i] for j in range(n)] for i in range(n)]
    seen, heap, tick = {str(X)}, [(0, 0, X, [])], count(1)
    while True:
        _, _, X, p = heapq.heappop(heap)
        if acyc(X[:n]): return p
        for k in range(n):
            Y = mut(X, k)
            if str(Y) not in seen: seen.add(str(Y)); heapq.heappush(heap, (sum(abs(x) for r in Y[n:] for x in r), next(tick), Y, p + [k]))

def finite(B):  # breadth-first search over the quivers with all |b_ij| <= 2 (complete in finite mutation type, FST)
    seen, q = {str(B)}, deque([(B, [])])
    while q:
        X, p = q.popleft()
        if acyc(X): return p
        for k in range(len(B)):
            Y = mut(X, k)
            if max(map(abs, sum(Y, []))) <= 2 and str(Y) not in seen: seen.add(str(Y)); q.append((Y, p + [k]))

def decide1(B):  # connected B: a mutation sequence to an acyclic quiver, or None
    n = len(B)
    if acyc(B): return []
    beta = max(map(abs, sum(B, []))); cap, unit = (n * (1 + beta)) ** (8 * n ** 5), False
    for perm in permutations(range(n)):
        o = Order(B, perm); unit |= o.unit
        for s in o.grid() if o.wild else []:
            G = o.descent(s, cap); C = G and o.walk(G, s)
            if C: return path(B, perm, C)
    return finite(B) if unit and beta <= 2 else None

def decide(B):
    assert all(B[i][j] == -B[j][i] and isinstance(B[i][j], int) for i in range(len(B)) for j in range(len(B)))
    seq = []
    for c in comps(B):
        p = decide1([[B[i][j] for j in c] for i in c])
        if p is None: return 'NO', None
        seq += [c[k] for k in p]
    return 'YES', seq

if __name__ == '__main__':
    B = ast.literal_eval(sys.argv[1])
    if not isinstance(B[0], list):  # upper triangle b_12, b_13, ..., b_(n-1)n
        n = next(n for n in count(2) if n * (n - 1) // 2 == len(B)); it = iter(B); B = [[0] * n for _ in range(n)]
        for i, j in ((i, j) for i in range(n) for j in range(i + 1, n)): B[i][j] = next(it); B[j][i] = -B[i][j]
    ans, seq = decide(B); print(ans)
    if seq is not None:
        for k in seq: B = mut(B, k)
        print('mutation sequence (0-based):', seq); print('acyclic quiver reached:', B)
