"""Accelerated psi-guided braid descent at one order (experiments for SIMPLE-POLY-PLAN.md, phase 2).

State: ordered basis w_1..w_n of Z^n (rows of W, coordinates in the basis of U), Gram matrix G = W U W^T, which
stays upper unitriangular, and heights h_a = psi(w_a) > 0.

Move rule (mirrors user-impl/is_mutation_acyclic_adj.sage, descend_adjacent, "first-found descent"):
  * pairs (a,b), a<b, in lexicographic order of positions; only pairs with G_ab > 0 that are wiggle-adjacent
    (no r in (a,b) with a <prec r <prec b, prec = transitive closure of G_xy != 0) are considered;
  * for each pair first moved=b (pivot a), then moved=a (pivot b): r = w_moved - G_ab w_pivot; the move is taken when
    |psi(r)| < psi(w_moved); r is sign-normalised to positive height (sign flips are free);
  * the wiggle puts the vectors of (a,b) that precede b (L) before a and the rest (R) after b; the pair then sits at
    positions (p,p+1), p = a+|L|, and becomes (v, w_a) if moved=b, (w_b, v) if moved=a.
  In braid_bfs.py terms, moved=a is the move (x,y) -> (y, s_y x) and moved=b is the inverse (x,y) -> (s_x y, x).
Stops: YES (G acyclic up to a sign change D), STUCK (no descending move), CAP.

Accelerations:
  (a) Euclid run: after a plain move on a pair with G_ab = 2, the pair (P,Q) at (p,p+1) has Q-P isotropic; the
      same move repeats, shifting both vectors by a fixed t (t = P-Q for moved=second, t = Q-P for moved=first).
      The run length K comes from one division; the first j < K at which the first-found rule would pick another
      move is found exactly: every quantity the rule looks at is a polynomial of degree <= 2 in j, so the rule's
      choice is constant between consecutive real roots, and we evaluate the rule at the integers next to each root.
  (b) Periodic fast-forward: if the last L <= 6n macro-steps repeat twice with equal descriptors, equal window matrix
      T and equal Gram block on the touched positions, find the number K of further windows by exponential search
      plus bisection on the predicate Q(k) = "from T^k W the engine replays the window exactly (same descriptors,
      never acyclic in between)". Q is checked exactly at the sampled k only (monotonicity is assumed in between,
      plus random spot checks); end states are compared with the baseline where it finishes.
"""
import sys, time, itertools, math, random
from fractions import Fraction
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/select/code')
import mutation_acyclic as M
import select_lib as SL
from mpmath import mp, mpf
import mpmath

TIE = mpf(10) ** -30          # relative near-tie threshold (flagged, not acted on)


def maxbits(W):
    return max((abs(x).bit_length() for r in W for x in r), default=0)


def matmul(A, B):
    Bt = list(zip(*B))
    return [[sum(a * b for a, b in zip(r, c)) for c in Bt] for r in A]


def matpow(T, k):
    n = len(T); R = [[int(i == j) for j in range(n)] for i in range(n)]; P = T
    while k:
        if k & 1: R = matmul(P, R)
        k >>= 1
        if k: P = matmul(P, P)
    return R


def gram_full(W, U):
    return matmul(matmul(W, U), [list(c) for c in zip(*W)])


def poly_mp(p, x):
    r = mpf(0)
    for c in reversed(p): r = r * x + c
    return r


# ---------------------------------------------------------------------------------------------------------------------
# beacon psi = s lam_+ + rel s^-1 lam_-   (lam_+- left eigenvectors of c = -U^-1 U^T for rho^+-1)
# rel = +1 is the adj.sage / ExactOrder normalisation (chi_U(x,x) > 0 for lam_+ + lam_- = chi_U(x,-)).
# ---------------------------------------------------------------------------------------------------------------------

class Beacon:
    def __init__(self, od, rel=1, s2base=2, s2root=None):
        self.od = od; self.n = od.n; self.rel = rel
        self.s2base = s2base; self.s2root = s2root if s2root is not None else od.n + 1   # s^2 = base^(1/root)
        self._cache = {}

    def rho(self, dps):
        R = self.od.R; R.refine_to(80)
        with mp.workdps(dps + 30):
            lo = mpf(R.lo().numerator) / R.lo().denominator; hi = mpf(R.hi().numerator) / R.hi().denominator
            x = (lo + hi) / 2; h = R.h; dh = [i * c for i, c in enumerate(h)][1:]
            for _ in range(400):
                dx = poly_mp(h, x) / poly_mp(dh, x); x -= dx
                if abs(dx) <= abs(x) * mpf(10) ** -(dps + 25): break
            assert lo <= x <= hi, 'Newton left the isolating interval'
            return +x

    def psi(self, dps):
        if dps not in self._cache:
            with mp.workdps(dps + 20):
                r = self.rho(dps)
                s = mpf(self.s2base) ** (mpf(1) / (2 * self.s2root))
                v = [s * poly_mp(a, r) + self.rel * poly_mp(b, r) / s for a, b in zip(self.od.lp, self.od.lm)]
                m = max(abs(x) for x in v); v = [x / m for x in v]
            self._cache[dps] = [+x for x in v]
        return self._cache[dps]


# ---------------------------------------------------------------------------------------------------------------------
# rule pieces
# ---------------------------------------------------------------------------------------------------------------------

def acyclic_D(G):
    """sign vector d with d_a d_b G_ab <= 0 for all a<b, or None (union-find with parity)."""
    n = len(G); par = list(range(n)); pty = [0] * n
    def find(x):
        p = 0
        while par[x] != x: p ^= pty[x]; x = par[x]
        return x, p
    for a in range(n):
        for b in range(a + 1, n):
            g = G[a][b]
            if g == 0: continue
            want = 1 if g > 0 else 0           # d_a != d_b iff G_ab > 0
            ra, pa = find(a); rb, pb = find(b)
            if ra == rb:
                if pa ^ pb != want: return None
            else: par[ra] = rb; pty[ra] = pa ^ pb ^ want
    return [1 - 2 * find(x)[1] for x in range(n)]


def choose(G, h, flags=None, tol=None):
    """first-found descending move of adj.sage: (a, b, moved, pivot, al, sg, L, R) or None."""
    n = len(G)
    prec = [[False] * n for _ in range(n)]
    for a in range(n - 1, -1, -1):
        pa = prec[a]
        for b in range(a + 1, n):
            if G[a][b] != 0: pa[b] = True
            else:
                for r in range(a + 1, b):
                    if pa[r] and prec[r][b]: pa[b] = True; break
    for a in range(n):
        for b in range(a + 1, n):
            al = G[a][b]
            if al <= 0: continue
            if any(prec[a][r] and prec[r][b] for r in range(a + 1, b)): continue
            for moved, pivot in ((b, a), (a, b)):
                d = 2 * h[moved] - al * h[pivot]          # |h_m - al h_p| < h_m  <=>  0 < al h_p < 2 h_m
                if tol is None: tol = mpf(10) ** (-(mp.dps // 2) - 20)    # >= 1e15 x the arithmetic error bound
                if flags is not None and abs(d) < tol: flags['tie'] += 1
                if d > 0:
                    rh = h[moved] - al * h[pivot]
                    if flags is not None and abs(rh) < tol: flags['zero'] += 1
                    L = [r for r in range(a + 1, b) if prec[r][b]]; R = [r for r in range(a + 1, b) if not prec[r][b]]
                    return (a, b, moved, pivot, al, 1 if rh > 0 else -1, L, R)
    return None


def desc_of(mv):
    a, b, moved, pivot, al, sg, L, R = mv
    return (a, b, tuple(L), moved == b, al, sg)


def block_kind(G, pos):
    import numpy as np
    pos = sorted(pos); A = np.array([[G[i][j] + G[j][i] for j in pos] for i in pos], dtype=float)
    ev = np.linalg.eigvalsh(A); neg = int((ev < -1e-9).sum()); zer = int((abs(ev) <= 1e-9).sum())
    kind = 'finite' if neg == 0 and zer == 0 else ('affine' if neg == 0 and zer == 1 else
                                                   ('semidef' if neg == 0 else 'indefinite'))
    return '%s%d' % (kind, len(pos))


# ---------------------------------------------------------------------------------------------------------------------
# engine
# ---------------------------------------------------------------------------------------------------------------------

class Engine:
    def __init__(self, U, beacon, mode='0', cap_macro=10 ** 5, cap_plain=None, cap_time=60.0, W=None,
                 check=False, record=False):
        self.U = [list(r) for r in U]; self.n = len(U); self.beacon = beacon; self.mode = mode
        self.cap_macro, self.cap_plain, self.cap_time = cap_macro, cap_plain, cap_time
        self.check = check; self.record = record
        n = self.n
        self.W = [list(r) for r in W] if W is not None else [[int(i == j) for j in range(n)] for i in range(n)]
        self.dps = 0; self.flags = dict(tie=0, zero=0, euclid_tie=0, ff_nonmono=0, prec_bumps=0)
        self.macros = 0; self.plain = 0; self.n_euclid = 0; self.euclid_moves = 0; self.n_ff = 0; self.ff_moves = 0
        self.ff_log = []; self.hist = []; self.trace = []
        self.set_prec(force=True)
        if W is None:                        # w_a = +-e_a with psi > 0
            for a in range(n):
                if self.h[a] < 0: self.W[a] = [-x for x in self.W[a]]
        self.G = gram_full(self.W, self.U); self.recompute_h()

    # precision: dps = 60 + 2*digits(max entry) (+ extra bits for look-ahead states)
    def need_dps(self, extra_bits=0, W=None):
        b = maxbits(self.W if W is None else W) + extra_bits
        return 60 + 2 * int(math.ceil(b * 0.30103)) + 10

    def set_prec(self, extra_bits=0, force=False, W=None):
        d = self.need_dps(extra_bits, W)
        mp.dps = max(mp.dps, self.dps)
        if force or d > self.dps:
            d = max(d, int(self.dps * 1.25) if self.dps else d)
            if self.dps: self.flags['prec_bumps'] += 1
            self.dps = d; mp.dps = d; self.psi = self.beacon.psi(d); self.recompute_h()

    def recompute_h(self):
        self.h = [mpmath.fdot([mpf(x) for x in w], self.psi) for w in self.W]

    def state(self):
        return [list(r) for r in self.W]

    # ---- plain move ---------------------------------------------------------------------------------------------
    def apply(self, mv):
        a, b, moved, pivot, al, sg, L, R = mv
        n = self.n; G = self.G; W = self.W; h = self.h
        src = list(range(a)) + L + [a, b] + R + list(range(b + 1, n)); p = a + len(L)
        v = [sg * (x - al * y) for x, y in zip(W[moved], W[pivot])]
        hv = sg * (h[moved] - al * h[pivot])
        gr = [sg * (G[moved][x] - al * G[pivot][x]) for x in range(n)]
        gc = [sg * (G[x][moved] - al * G[x][pivot]) for x in range(n)]
        if moved == b: src[p], src[p + 1] = None, a
        else: src[p], src[p + 1] = b, None
        nG = [[0] * n for _ in range(n)]
        for i in range(n):
            si = src[i]
            for j in range(n):
                sj = src[j]
                if si is None: nG[i][j] = 1 if sj is None else gr[sj]
                elif sj is None: nG[i][j] = gc[si]
                else: nG[i][j] = G[si][sj]
        self.W = [v if s is None else W[s] for s in src]
        self.h = [hv if s is None else h[s] for s in src]
        self.G = nG
        Mm = None
        if 'b' in self.mode:
            Mm = []
            for s in src:
                if s is None:
                    r = [0] * n; r[moved] += sg; r[pivot] -= sg * al; Mm.append(r)
                else: Mm.append([int(j == s) for j in range(n)])
        if self.check:
            assert all(nG[i][j] == 0 for i in range(n) for j in range(i)) and all(nG[i][i] == 1 for i in range(n))
        return p, Mm

    # ---- (a) Euclid run --------------------------------------------------------------------------------------------
    def euclid(self, p, dirB):
        """continue the move just made on the affine pair at (p,p+1); returns (run, Mmat or None)."""
        n = self.n; G = self.G; W = self.W; h = self.h
        if G[p][p + 1] != 2: return 0, None
        if dirB:
            t = [x - y for x, y in zip(W[p], W[p + 1])]; ht = h[p] - h[p + 1]; H0 = h[p]
            c = {x: G[x][p] - G[x][p + 1] for x in range(p)}; r = {x: G[p][x] - G[p + 1][x] for x in range(p + 2, n)}
        else:
            t = [y - x for x, y in zip(W[p], W[p + 1])]; ht = h[p + 1] - h[p]; H0 = h[p + 1]
            c = {x: G[x][p + 1] - G[x][p] for x in range(p)}; r = {x: G[p + 1][x] - G[p][x] for x in range(p + 2, n)}
        if ht >= 0: return 0, None
        ratio = H0 / (-ht)
        if abs(ratio - mpmath.nint(ratio)) < TIE * ratio: self.flags['euclid_tie'] += 1
        K = int(mpmath.ceil(ratio)) - 1
        if K <= 0: return 0, None
        # precision for look-ahead states
        self.set_prec(extra_bits=K.bit_length() + maxbits([t]) + 2)
        G = self.G; h = self.h
        if dirB: ht = h[p] - h[p + 1]
        else: ht = h[p + 1] - h[p]
        roots = []
        def lin(a0, a1):
            if a1 != 0: roots.append(-mpf(a0) / a1)
        def quad(q2, q1, q0):
            if q2 == 0: lin(q0, q1); return
            disc = q1 * q1 - 4 * q2 * q0
            if disc < 0: return
            sd = mpmath.sqrt(disc); roots.append((-q1 - sd) / (2 * q2)); roots.append((-q1 + sd) / (2 * q2))
        for x in range(p):
            for q in (p, p + 1):
                g0 = G[x][q]; cx = c[x]; lin(g0, cx)
                lin(g0 * h[x] - 2 * h[q], cx * h[x] - 2 * ht)
                quad(cx * ht, g0 * ht + cx * h[q], g0 * h[q] - 2 * h[x])
        for x in range(p + 2, n):
            for q in (p, p + 1): lin(G[q][x], r[x])
        E = {0}
        for z in roots:
            if z < -3 or z > K + 3: continue
            f = int(mpmath.floor(z))
            for dd in (-1, 0, 1, 2):
                if 0 <= f + dd <= K - 1: E.add(f + dd)
        want = (p, p + 1, p + 1 if dirB else p, p if dirB else p + 1, 2, -1, [], [])   # continuing moves flip sign
        run = K
        for j in sorted(E):
            Gj = [row[:] for row in G]; hj = h[:]
            for x in range(p):
                Gj[x][p] += j * c[x]; Gj[x][p + 1] += j * c[x]
            for x in range(p + 2, n):
                Gj[p][x] += j * r[x]; Gj[p + 1][x] += j * r[x]
            hj[p] = h[p] + j * ht; hj[p + 1] = h[p + 1] + j * ht
            if acyclic_D(Gj) is not None or choose(Gj, hj, self.flags) != want:
                run = j; break
        if run == 0: return 0, None
        for i in range(n):
            W[p][i] += run * t[i]; W[p + 1][i] += run * t[i]
        for x in range(p):
            G[x][p] += run * c[x]; G[x][p + 1] += run * c[x]
        for x in range(p + 2, n):
            G[p][x] += run * r[x]; G[p + 1][x] += run * r[x]
        self.set_prec(); self.recompute_h()
        if self.check:
            assert gram_full(self.W, self.U) == self.G
        Mm = None
        if 'b' in self.mode:
            Mm = [[int(i == j) for j in range(n)] for i in range(n)]
            tv = [0] * n
            if dirB: tv[p], tv[p + 1] = 1, -1
            else: tv[p], tv[p + 1] = -1, 1
            for q in (p, p + 1):
                for j in range(n): Mm[q][j] += run * tv[j]
        return run, Mm

    # ---- one macro-step (no (b)) -----------------------------------------------------------------------------------
    def macro(self):
        """returns (desc, Mmat, plain_count) or None if stuck."""
        mv = choose(self.G, self.h, self.flags)
        if mv is None: return None
        d0 = desc_of(mv)
        p, Mm = self.apply(mv); cnt = 1
        if maxbits([self.W[p], self.W[p + 1]]) * 0.30103 * 2 + 60 > self.dps: self.set_prec()
        if 'a' in self.mode and mv[4] == 2:
            dirB = mv[2] == mv[1]
            run, Me = self.euclid(p, dirB)
            if run:
                cnt += run; self.n_euclid += 1; self.euclid_moves += run
                if Mm is not None: Mm = matmul(Me, Mm)
                dterm = None
                if acyclic_D(self.G) is None:
                    mv2 = choose(self.G, self.h, self.flags)
                    want = (p, p + 1, p + 1 if dirB else p, p if dirB else p + 1, 2)
                    if mv2 is not None and mv2[:5] == want and mv2[6] == [] :
                        if mv2[5] == -1: self.flags['euclid_tie'] += 1     # terminal move should have sg = +1
                        dterm = desc_of(mv2); _, M2 = self.apply(mv2); cnt += 1
                        if Mm is not None: Mm = matmul(M2, Mm)
                return ('E', d0, run, dterm), Mm, cnt
        return d0, Mm, cnt

    # ---- (b) periodic fast-forward ---------------------------------------------------------------------------------
    def replay_ok(self, W0, descs):
        sub = Engine(self.U, self.beacon, mode=self.mode.replace('b', ''), W=W0, cap_time=1e9)
        sub.flags = self.flags
        for d in descs:
            if acyclic_D(sub.G) is not None: return False
            r = sub.macro()
            if r is None or r[0] != d: return False
        return True

    def try_ff(self):
        n = self.n; H = self.hist
        for L in range(1, 6 * n + 1):
            if len(H) < 2 * L: break
            w1, w2 = H[-2 * L:-L], H[-L:]
            if [x[0] for x in w1] != [x[0] for x in w2]: continue
            T1 = [[int(i == j) for j in range(n)] for i in range(n)]
            for x in w1: T1 = matmul(x[1], T1)
            T2 = [[int(i == j) for j in range(n)] for i in range(n)]
            for x in w2: T2 = matmul(x[1], T2)
            if T1 != T2: continue
            touched = [i for i in range(n) if T1[i] != [int(i == j) for j in range(n)]]
            for x in w1:
                d = x[0][1] if x[0][0] == 'E' else x[0]
                a, b = d[0], d[1]; touched += list(range(a, b + 1))
            touched = sorted(set(touched))
            Gs = [w1[0][2], w2[0][2], self.G]
            blocks = [[[g[i][j] for j in touched] for i in touched] for g in Gs]
            if not (blocks[0] == blocks[1] == blocks[2]): continue
            descs = [x[0] for x in w2]; W = self.W; T = T1
            def Q(k):
                Wk = matmul(matpow(T, k), W)
                self.set_prec(W=Wk)
                ok = self.replay_ok(Wk, descs)
                mp.dps = self.dps
                return ok
            if not Q(0): return False
            good, bad = 0, None; i = 1
            while bad is None:
                k = (1 << i) - 1
                if i > 400: return False
                if Q(k): good = k; i += 1
                else: bad = k
            while bad - good > 1:
                mid = (good + bad) // 2
                if Q(mid): good = mid
                else: bad = mid
            K = bad                                          # windows 0..K-1 replay (checked at sampled k)
            rng = random.Random(K)
            for _ in range(4):                               # spot checks of monotonicity
                if K > 2:
                    j = rng.randrange(1, K)
                    if not Q(j): self.flags['ff_nonmono'] += 1; K = j    # truncate (conservative)
            if K <= 0: return False
            per = sum(x[3] for x in w2)
            self.W = matmul(matpow(T, K), self.W); self.set_prec()
            self.G = gram_full(self.W, self.U); self.recompute_h()
            self.n_ff += 1; self.ff_moves += K * per; self.plain += K * per
            self.ff_log.append(dict(L=L, K=K, per=per, touched=len(touched), kind=block_kind(Gs[2], touched),
                                    euclid_in_window=sum(1 for x in w2 if x[0][0] == 'E')))
            self.hist = []
            return True
        return False

    # ---- main loop ---------------------------------------------------------------------------------------------
    def run(self):
        t0 = time.time()
        while True:
            if acyclic_D(self.G) is not None: out = 'YES'; break
            if self.macros >= self.cap_macro or (self.cap_plain is not None and self.plain >= self.cap_plain) or \
                    time.time() - t0 > self.cap_time:
                out = 'CAP'; break
            Gstart = self.G
            r = self.macro()
            if r is None: out = 'STUCK'; break
            d, Mm, cnt = r
            self.macros += 1; self.plain += cnt
            if self.record: self.trace.append(d)
            if 'b' in self.mode:
                self.hist.append((d, Mm, Gstart, cnt))
                if len(self.hist) > 12 * self.n + 4: self.hist.pop(0)
                if self.try_ff(): self.macros += 1
        self.seconds = time.time() - t0
        return out

    def summary(self):
        return dict(macros=self.macros, plain=self.plain, euclid=self.n_euclid, euclid_moves=self.euclid_moves,
                    ff=self.n_ff, ff_moves=self.ff_moves, ff_log=self.ff_log, flags=dict(self.flags),
                    seconds=round(self.seconds, 4), maxbits_W=maxbits(self.W), dps=self.dps)


# ---------------------------------------------------------------------------------------------------------------------
# drivers
# ---------------------------------------------------------------------------------------------------------------------

def descend(od, mode='0', rel=1, s2base=2, s2root=None, **kw):
    bc = Beacon(od, rel, s2base, s2root)
    e = Engine(od.U, bc, mode, **kw); out = e.run()
    return out, e


def two_test(B, mode='a', rel=1, sel=None, **kw):
    """(answer, reason, engine or None, select result)."""
    r = sel if sel is not None else SL.select(B)
    if r.get('status') == 'nolambda': return 'NO', 'nolambda', None, r
    if r.get('type') != 'wild': return 'NA', 'type=%s' % r.get('type'), None, r
    st = r['+']['status']
    if st != 'pass': return 'NO', 'lam+ ' + st, None, r
    out, e = descend(r['+']['od'], mode, rel, **kw)
    return ('YES' if out == 'YES' else 'NO'), out, e, r


if __name__ == '__main__':
    for j in range(1, 8):
        k = 2 ** j; B = M.from_upper((k + 2, -k, 2)); od = M.ExactOrder(B, (0, 1, 2))
        for mode in ('0', 'a', 'ab'):
            out, e = descend(od, mode, check=True)
            print(k, mode, out, e.summary())
