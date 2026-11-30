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

Arithmetic: W, G exact integers. Heights are mpmath numbers recomputed from the integer vectors (fdot) with the
absolute error bound errh = n * max|w| * 10^(6-dps) (psi is normalised to max |psi_k| = 1). Every sign the rule
looks at is certified: if a quantity is within 100x its error bound, dps is doubled and the step is redone
(flags['prec_bumps']). So the decisions are exact.

Accelerations:
  (a) Euclid run: after a plain move on a pair with G_ab = 2, the pair (P,Q) at (p,p+1) has Q-P isotropic; the
      same move repeats, shifting both vectors by a fixed t (t = P-Q for moved=second, t = Q-P for moved=first),
      each continuing move having sign -1. The run length K comes from one division; the first j < K at which the
      first-found rule would pick another move (or G is acyclic) is found exactly: every quantity the rule looks at
      is a polynomial of degree <= 2 in j, so the rule's choice is constant between consecutive real roots, and we
      evaluate the rule at the integers next to each root.
  (b) Periodic fast-forward: if the last L <= 6n macro-steps repeat twice with equal descriptors, equal window matrix
      T and equal Gram block on the touched positions, find the number K of further windows by exponential search
      plus bisection on the predicate Q(k) = "from T^k W the engine replays the window exactly (same descriptors,
      never acyclic in between)". Q is checked exactly at the sampled k only (monotonicity in k is assumed in
      between, plus 4 random spot checks); end states are compared with the baseline where it finishes.
"""
import sys, time, itertools, math, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/select/code')
import mutation_acyclic as M
import select_lib as SL
from mpmath import mp, mpf
import mpmath

MAXDPS = 40000


class NeedPrec(Exception): pass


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
# s^2 = s2base^(1/s2root), default 2^(1/(n+1)) as in adj.sage.
# ---------------------------------------------------------------------------------------------------------------------

class Beacon:
    def __init__(self, od, rel=1, s2base=2, s2root=None):
        self.od = od; self.n = od.n; self.rel = rel
        self.s2base = s2base; self.s2root = s2root if s2root is not None else od.n + 1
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
            self._cache[dps] = v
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


def choose(G, h, errh, W=None, zero=None, flags=None, rule=None):
    """first-found descending move of adj.sage: (a, b, moved, pivot, al, sg, L, R) or None. Raises NeedPrec when a
    sign is not certified by the absolute height error bound errh. Every compared quantity is psi(u) for an integer
    vector u; with W and an exact zero test `zero(u)` an exact tie is detected instead: psi(u) = 0 for
    d = 2h_m - al h_p means "not strictly descending" (skipped); for the new height it returns ('ZERO', move).
    rule = (dirs, lov) restricts the non-affine moves (al != 2; affine pairs are always allowed, they start Euclid
    jumps): dirs in {'both', 'fwd', 'inv'} (fwd: moved = first, (x,y) -> (y, +-(x-gy)); inv: moved = second,
    (x,y) -> (+-(y-gx), x)); lov = (num, den): only moves with den*|h_new| < num*h_moved (Lovasz-type)."""
    dirs, lov = rule if rule is not None else ('both', None)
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
                if al != 2 and dirs != 'both' and dirs != ('inv' if moved == b else 'fwd'): continue
                d = 2 * h[moved] - al * h[pivot]          # |h_m - al h_p| < h_m  <=>  0 < al h_p < 2 h_m
                if abs(d) <= 100 * (2 + al) * errh:
                    if zero is not None and zero([2 * x - al * y for x, y in zip(W[moved], W[pivot])]):
                        if flags is not None: flags['exact_tie'] += 1
                        continue
                    raise NeedPrec()
                if d > 0:
                    rh = h[moved] - al * h[pivot]
                    L = [r for r in range(a + 1, b) if prec[r][b]]; R = [r for r in range(a + 1, b) if not prec[r][b]]
                    if abs(rh) <= 100 * (1 + al) * errh:
                        if zero is not None and zero([x - al * y for x, y in zip(W[moved], W[pivot])]):
                            return ('ZERO', (a, b, moved, pivot, al, 0, L, R))
                        raise NeedPrec()
                    sg = 1 if rh > 0 else -1
                    if lov is not None and al != 2:
                        num, den = lov; z = num * h[moved] - den * sg * rh
                        if abs(z) <= 100 * (num + den * (1 + al)) * errh:
                            if zero is not None and zero([num * x - den * sg * (x - al * y) for x, y in zip(W[moved], W[pivot])]):
                                continue
                            raise NeedPrec()
                        if z < 0: continue
                    return (a, b, moved, pivot, al, sg, L, R)
    return None


def choose_rule(G, h, errh, W=None, zero=None, flags=None, rule=None):
    """dispatch: rule[0] in {'both','fwd','inv'} -> choose; 'fwdfirst' -> first forward move, else first inverse move;
    'best' -> among all descending moves (both directions) the one with the smallest h_new/h_moved (affine pairs are
    taken first-found, as they start Euclid jumps)."""
    if rule is None or rule[0] in ('both', 'fwd', 'inv'): return choose(G, h, errh, W, zero, flags, rule)
    if rule[0] == 'fwdfirst':
        mv = choose(G, h, errh, W, zero, flags, ('fwd', rule[1]))
        if mv is not None and mv[0] != 'ZERO' and (mv[4] != 2 or mv[2] == mv[0]): return mv
        mv2 = choose(G, h, errh, W, zero, flags, ('inv', rule[1]))
        return mv2 if mv2 is not None else mv
    if rule[0] == 'best':
        n = len(G); best = None; Gm = [row[:] for row in G]
        # enumerate candidates by repeatedly masking the found pair (first-found order), keep the best ratio
        tried = set()
        while True:
            mv = choose(Gm, h, errh, W, zero, flags, ('both', rule[1]))
            if mv is None or mv[0] == 'ZERO': break
            a, b, moved, pivot, al = mv[:5]
            if al == 2: return mv if best is None else best[1]
            ratio = abs(h[moved] - al * h[pivot]) / h[moved]
            if best is None or ratio < best[0]: best = (ratio, mv)
            # also the other direction of the same pair, if descending
            other = (pivot, moved)
            d = 2 * h[other[0]] - al * h[other[1]]
            if d > 100 * (2 + al) * errh:
                r2 = abs(h[other[0]] - al * h[other[1]]) / h[other[0]]
                if r2 < best[0]:
                    rh = h[other[0]] - al * h[other[1]]
                    best = (r2, (a, b, other[0], other[1], al, 1 if rh > 0 else -1, mv[6], mv[7]))
            Gm[a][b] = -abs(Gm[a][b]) if Gm[a][b] != 0 else Gm[a][b]   # hide this pair (keeps the zero pattern)
            if (a, b) in tried: break
            tried.add((a, b))
        return None if best is None else best[1]
    raise ValueError(rule)


def desc_of(mv):
    a, b, moved, pivot, al, sg, L, R = mv
    return (a, b, tuple(L), moved == b, al, sg)


def block_kind(G, pos):
    import numpy as np
    pos = sorted(pos); A = np.array([[float(G[i][j] + G[j][i]) for j in pos] for i in pos])
    ev = np.linalg.eigvalsh(A); neg = int((ev < -1e-9).sum()); zer = int((abs(ev) <= 1e-9).sum())
    kind = 'finite' if neg == 0 and zer == 0 else ('affine' if neg == 0 and zer == 1 else
                                                   ('semidef' if neg == 0 else 'indefinite'))
    return '%s%d' % (kind, len(pos))


# ---------------------------------------------------------------------------------------------------------------------
# engine
# ---------------------------------------------------------------------------------------------------------------------

class Engine:
    def __init__(self, U, beacon, mode='0', cap_macro=10 ** 5, cap_plain=None, cap_time=60.0, W=None,
                 check=False, record=False, dps0=0, rule=None, potlog=False):
        self.U = [list(r) for r in U]; self.n = len(U); self.beacon = beacon; self.mode = mode
        self.cap_macro, self.cap_plain, self.cap_time = cap_macro, cap_plain, cap_time
        self.check = check; self.record = record; self.rule = rule; self.potlog = potlog; self.pot = []
        n = self.n
        self.W = [list(r) for r in W] if W is not None else [[int(i == j) for j in range(n)] for i in range(n)]
        self.dps = 0; self.flags = dict(prec_bumps=0, euclid_short=0, ff_nonmono=0, maxdps=0, exact_tie=0, euclid_abort=0)
        self.macros = 0; self.plain = 0; self.n_euclid = 0; self.euclid_moves = 0; self.n_ff = 0; self.ff_moves = 0
        self.ff_log = []; self.hist = []; self.trace = []; self.seconds = 0.0
        self.set_prec(force=True, floor=dps0); self.init_zero = False
        if W is None:                        # w_a = +-e_a with psi > 0
            for a in range(n):
                while abs(self.h[a]) <= 100 * self.errh():
                    if self.zero(self.W[a]): self.init_zero = True; break     # psi(e_a) = 0 exactly
                    self.bump()
                if self.h[a] < 0: self.W[a] = [-x for x in self.W[a]]
        self.G = gram_full(self.W, self.U); self.recompute_h()

    # ---- precision ----------------------------------------------------------------------------------------------
    def need_dps(self, extra_bits=0, W=None):
        b = maxbits(self.W if W is None else W) + extra_bits
        return 60 + 2 * int(math.ceil(b * 0.30103)) + 10

    def set_prec(self, extra_bits=0, force=False, W=None, floor=0):
        d = max(self.need_dps(extra_bits, W), floor)
        if force or d > self.dps:
            if self.dps: d = max(d, int(self.dps * 1.25))
            self.dps = d; self.psi = self.beacon.psi(d)
            mp.dps = d; self.recompute_h()
        mp.dps = self.dps

    def bump(self):
        self.flags['prec_bumps'] += 1
        if self.dps * 2 > MAXDPS: raise RuntimeError('precision limit reached')
        self.dps *= 2; self.psi = self.beacon.psi(self.dps); mp.dps = self.dps; self.recompute_h()
        self.flags['maxdps'] = max(self.flags['maxdps'], self.dps)

    def errh(self, W=None):
        return self.n * mpf(2) ** maxbits(self.W if W is None else W) * mpf(10) ** (6 - self.dps)

    def hvec(self, w):
        return mpmath.fdot([mpf(x) for x in w], self.psi)

    def recompute_h(self):
        self.h = [self.hvec(w) for w in self.W]

    def zero(self, u):
        od = self.beacon.od
        return od.R.is_zero(M.lin(u, od.lp)) and od.R.is_zero(M.lin(u, od.lm))

    def pick(self):
        while True:
            try: return choose_rule(self.G, self.h, self.errh(), self.W, self.zero, self.flags, self.rule)
            except NeedPrec: self.bump()

    # ---- plain move ---------------------------------------------------------------------------------------------
    def apply(self, mv):
        a, b, moved, pivot, al, sg, L, R = mv
        n = self.n; G = self.G; W = self.W; h = self.h
        src = list(range(a)) + L + [a, b] + R + list(range(b + 1, n)); p = a + len(L)
        v = [sg * (x - al * y) for x, y in zip(W[moved], W[pivot])]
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
        self.G = nG
        if self.need_dps() > self.dps: self.set_prec()
        else: self.h = [self.hvec(v) if s is None else h[s] for s in src]
        Mm = None
        if 'b' in self.mode:
            Mm = []
            for s in src:
                if s is None:
                    r = [0] * n; r[moved] += sg; r[pivot] -= sg * al; Mm.append(r)
                else: Mm.append([int(j == s) for j in range(n)])
        if self.check:
            assert all(nG[i][j] == 0 for i in range(n) for j in range(i)) and all(nG[i][i] == 1 for i in range(n))
            assert self.h[p] > 0 and self.h[p + 1] > 0
        return p, Mm

    # ---- (a) Euclid run --------------------------------------------------------------------------------------------
    def euclid(self, p, dirB):
        for _ in range(4):
            try: return self._euclid(p, dirB)
            except NeedPrec: self.bump()
        self.flags['euclid_abort'] += 1
        return 0, None

    def _euclid(self, p, dirB):
        """continue the move just made on the affine pair at (p,p+1); returns (run, Mmat or None)."""
        n = self.n; G = self.G; W = self.W
        if G[p][p + 1] != 2: return 0, None
        if dirB:
            t = [x - y for x, y in zip(W[p], W[p + 1])]; i0 = p
            c = {x: G[x][p] - G[x][p + 1] for x in range(p)}; r = {x: G[p][x] - G[p + 1][x] for x in range(p + 2, n)}
        else:
            t = [y - x for x, y in zip(W[p], W[p + 1])]; i0 = p + 1
            c = {x: G[x][p + 1] - G[x][p] for x in range(p)}; r = {x: G[p + 1][x] - G[p][x] for x in range(p + 2, n)}
        h = self.h; ht = self.hvec(t); e0 = self.errh()
        if ht >= -100 * e0:
            if abs(ht) <= 100 * e0: raise NeedPrec()
            return 0, None
        H0 = h[i0]; ratio = H0 / (-ht); m = int(mpmath.nint(ratio))
        if abs(H0 + m * ht) <= 100 * (1 + m) * e0: raise NeedPrec()
        K = int(mpmath.ceil(ratio)) - 1             # continuing steps j = 0..K-1 keep the new height positive
        if K <= 0: return 0, None
        WK = [[x + K * y for x, y in zip(W[q], t)] for q in (p, p + 1)] + W
        self.set_prec(W=WK); h = self.h; ht = self.hvec(t)
        el = (2 * K + 3) * self.errh(W=WK)
        roots = [mpf(K - 1)]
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
                if self.rule is not None and self.rule[1] is not None:     # Lovasz-type condition, both signs
                    num, den = self.rule[1]
                    for sg in (1, -1):
                        # moved = q: num h_q(j) - den sg (h_q(j) - g(j) h_x)          (linear in j)
                        lin(num * h[q] - den * sg * (h[q] - g0 * h[x]), num * ht - den * sg * (ht - cx * h[x]))
                        # moved = x: num h_x - den sg (h_x - g(j) h_q(j))              (quadratic in j)
                        quad(den * sg * cx * ht, den * sg * (g0 * ht + cx * h[q]), num * h[x] - den * sg * (h[x] - g0 * h[q]))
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
            if acyclic_D(Gj) is not None or choose_rule(Gj, hj, el, rule=self.rule) != want:
                run = j; break
        if run == 0: return 0, None
        if run < K: self.flags['euclid_short'] += 1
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
        mp.dps = self.dps
        mv = self.pick()
        if mv is None: return None
        if mv[0] == 'ZERO': return 'ZERO'
        d0 = desc_of(mv)
        if self.potlog:
            hm, hp = self.h[mv[2]], self.h[mv[3]]
            self.lastmv = (mv[0], mv[1], round(float(mpmath.log10(hp / hm)), 6),
                           round(float(mpmath.log10(abs(hm - mv[4] * hp) / hm)), 6))
        p, Mm = self.apply(mv); cnt = 1
        if 'a' in self.mode and mv[4] == 2:
            dirB = mv[2] == mv[1]
            run, Me = self.euclid(p, dirB)
            if run:
                cnt += run; self.n_euclid += 1; self.euclid_moves += run
                if Mm is not None: Mm = matmul(Me, Mm)
                dterm = None
                if acyclic_D(self.G) is None:
                    mv2 = self.pick()
                    if mv2 is not None and mv2[0] == 'ZERO': mv2 = None
                    want = (p, p + 1, p + 1 if dirB else p, p if dirB else p + 1, 2)
                    if mv2 is not None and mv2[:5] == want and mv2[6] == [] and mv2[5] == 1:   # terminal move
                        dterm = desc_of(mv2); _, M2 = self.apply(mv2); cnt += 1
                        if Mm is not None: Mm = matmul(M2, Mm)
                return ('E', d0, run, dterm), Mm, cnt
        return d0, Mm, cnt

    # ---- (b) periodic fast-forward ---------------------------------------------------------------------------------
    def replay_ok(self, W0, descs):
        sub = Engine(self.U, self.beacon, mode=self.mode.replace('b', ''), W=W0, cap_time=1e9, dps0=self.dps, rule=self.rule)
        try:
            for d in descs:
                if acyclic_D(sub.G) is not None: return False
                r = sub.macro()
                if r is None or r == 'ZERO' or r[0] != d: return False
            return True
        finally:
            self.flags['prec_bumps'] += sub.flags['prec_bumps']
            if sub.dps > self.dps: self.dps = sub.dps; self.psi = self.beacon.psi(self.dps)
            mp.dps = self.dps; self.recompute_h()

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
                touched += list(range(d[0], d[1] + 1))
            touched = sorted(set(touched))
            Gs = [w1[0][2], w2[0][2], self.G]
            blocks = [[[g[i][j] for j in touched] for i in touched] for g in Gs]
            if not (blocks[0] == blocks[1] == blocks[2]): continue
            descs = [x[0] for x in w2]; W = [r[:] for r in self.W]; T = T1
            def Q(k): return self.replay_ok(matmul(matpow(T, k), W), descs)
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
            self.W = matmul(matpow(T, K), W); self.set_prec()
            self.G = gram_full(self.W, self.U); self.recompute_h()
            self.n_ff += 1; self.ff_moves += K * per; self.plain += K * per
            self.ff_log.append(dict(L=L, K=K, per=per, touched=len(touched), kind=block_kind(Gs[2], touched),
                                    euclid_in_window=sum(1 for x in w2 if x[0][0] == 'E')))
            if self.potlog: self.potrec(('F', L, K), K * per)
            self.hist = []
            return True
        return False

    # ---- main loop ---------------------------------------------------------------------------------------------
    def potrec(self, d, cnt):
        """per-macro record for the potential study: [type, dir, wiggle, g, k, log10 heights (positional),
        log10 sum|G_ab|, log10 max|G_ab|, sum log10 |w_a|_inf, log10 sum h_a, log10 max h_a, log10 P8]."""
        if d is None: typ, dr, wig, g, k = 'start', '-', 0, 0, 0
        elif d[0] == 'F': typ, dr, wig, g, k = 'ff', '-', 0, 0, d[2]
        else:
            base = d[1] if d[0] == 'E' else d
            a, b, L, movedb, g = base[0], base[1], base[2], base[3], base[4]
            dr = 'inv' if movedb else 'fwd'; wig = int(b - a > 1)
            typ = 'euclid' if d[0] == 'E' else ('hyp' if g >= 3 else ('aff1' if g == 2 else 'fin'))
            k = cnt
        n = self.n; G = self.G; h = self.h
        lh = [float(mpmath.log10(x)) for x in h]
        off = [abs(G[i][j]) for i in range(n) for j in range(i + 1, n)]
        s5 = sum(off); m6 = max(off) if off else 0
        p7 = sum(math.log10(max(abs(x) for x in w)) for w in self.W)
        p8 = sum(h[i] * sum(1 for j in range(i + 1, n) if G[i][j] != 0) for i in range(n))
        gm = sum(1 << (i * n + j) for i in range(n) for j in range(i + 1, n) if G[i][j] != 0)
        mvinfo = list(self.lastmv) if (d is not None and d[0] != 'F' and getattr(self, 'lastmv', None)) else None
        self.pot.append([typ, dr, wig, g, k, [round(x, 6) for x in lh],
                         round(math.log10(s5), 6) if s5 else None, round(math.log10(m6), 6) if m6 else None, round(p7, 6),
                         round(float(mpmath.log10(sum(h))), 6), round(max(lh), 6),
                         round(float(mpmath.log10(p8)), 6) if p8 > 0 else None, gm, mvinfo])

    def invariant_J(self):
        """J = h G^-1 h^T (= psi U^-1 psi^T, braid invariant): solve G x = h^T by back substitution."""
        n = self.n; x = [mpf(0)] * n
        for i in range(n - 1, -1, -1):
            x[i] = self.h[i] - sum(self.G[i][j] * x[j] for j in range(i + 1, n))
        return mpmath.fsum(self.h[i] * x[i] for i in range(n))

    def run(self):
        t0 = time.time()
        if self.potlog: self.J0 = self.invariant_J(); self.potrec(None, 0)
        while True:
            if self.init_zero: out = 'ZERO'; break
            if acyclic_D(self.G) is not None: out = 'YES'; break
            if self.macros >= self.cap_macro or (self.cap_plain is not None and self.plain >= self.cap_plain) or \
                    time.time() - t0 > self.cap_time:
                out = 'CAP'; break
            Gstart = self.G
            r = self.macro()
            if r is None: out = 'STUCK'; break
            if r == 'ZERO': out = 'ZERO'; break
            d, Mm, cnt = r
            self.macros += 1; self.plain += cnt
            if self.record: self.trace.append(d)
            if self.potlog: self.potrec(d, cnt)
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
    return ('YES' if out == 'YES' else 'NO'), out, e, r   # STUCK / ZERO / CAP -> NO


if __name__ == '__main__':
    for j in (1, 2, 3, 5, 8, 20, 60):
        k = 2 ** j; B = M.from_upper((k + 2, -k, 2)); od = M.ExactOrder(B, (0, 1, 2))
        for mode in ('0', 'a', 'ab'):
            if mode == '0' and j > 12: continue
            out, e = descend(od, mode, check=True)
            print(k, mode, out, e.summary())
