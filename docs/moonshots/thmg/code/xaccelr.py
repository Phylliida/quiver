"""Exact ACCEL-R (Theorem G' of thmg/NOTES.md) with straight-line-play (SLP) top reductions.

ACCEL-R(I):  while I has a positive pair:
                 if some positive pair of I has a THICK macro-move (gain >= 2): do the best one   [thick step]
                 else: y = a vector of maximal height in I; ACCEL-R(I - {y});                     [episode]
                       top reduction of y modulo S = I - {y} (now obtuse) by the SLP, to a T-position.
Top reduction = SLP of ug/NOTES Lemma 4: f' in the open chamber with positions q = -g (g > 0), fire the i with
p_i > 0 minimising (-q_i/p_i, i), stop at dominance (p <= 0) or before a case-2 firing.
  gmode 'perron' (default): g rational; if the Gram matrix A of S is connected with exactly one negative eigenvalue
     (Lorentzian), g is a rational approximation of the Perron vector of 2I - A with g^T A^{-1} g < 0, i.e. f' is
     TIMELIKE (what the H^2 arguments of ug Props 7, 8 and Lemma 11 use; f0 itself is irrational);
     otherwise g_i = 1 + (i^2+1)/10007.
  gmode 'h': g = h (heights of S), as in ug/code/slp.py.
Macro-firings: M1 single firing; M2 closed-form maximal SLP alternation on a pair with A_ij = -2 (A~1 run; any
rank: ug Lemma 9 formulas, one extra coordinate per node); M3 the A~2 jump (ug Lemma 10) when S is of type A~2,
done at the start of the reduction. Every macro-firing is a composition of case-1 firings y -> s_sigma(y).

All arithmetic exact: lattice vectors in e-coordinates (integers), heights in Z[rho] (the solver's Rho), q rational
(or in Z[rho] for gmode 'h'). Statistics: thick steps / episodes / directly-followed episodes per level, per-episode
macro counts, exact check of Lemma D' (h_end < h_start / 2 for directly-followed episodes)."""
import sys, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/accel/code')
import mutation_acyclic as M
import xalgn
from xalgn import psub, pscale, pmul, padd
from fractions import Fraction as Fr
from math import floor


class Zero(Exception):
    pass


class Cap(Exception):
    pass


def floor_dir(st, num, den, side):
    """floor(num/den + side*eps) for den > 0 (num, den in Z[rho]); side = +1/-1 resolves num/den in Z."""
    R = st.R
    while True:
        plo, phi = R.bounds(R.reduce(num)); qlo, qhi = R.bounds(R.reduce(den))
        if qlo > 0:
            c = [plo / qlo, plo / qhi, phi / qlo, phi / qhi]
            k0, k1 = floor(min(c)), floor(max(c))
            if k1 - k0 <= 2: break
        R.refine()
    for k in range(k1 + 1, k0 - 2, -1):          # largest k with num - k den >= 0
        sg = st.sgn(psub(num, pscale(den, k)))
        if sg >= 0:
            if sg == 0 and side < 0: return k - 1
            return k
    raise AssertionError('floor_dir')


def floor_dir_q(x, side):
    k = floor(x)
    if x == k and side < 0: return k - 1
    return k


A2_WORDS = [(), (0,), (1,), (0, 1), (1, 0), (0, 1, 0)]


def pos_fire(P, i, A, add, scale):
    """positions P o s_i: P_i -> -P_i, P_j -> P_j - A_ij P_i."""
    vi = P[i]; out = []
    for j in range(len(P)):
        if j == i: out.append(scale(vi, -1))
        else: out.append(add(P[j], scale(vi, -A[i][j])))
    return out


iadd = lambda a, b: a + b
iscale = lambda a, k: a * k


def solve_frac(A, b):
    """A x = b over Q (A invertible)."""
    r = len(A); Mx = [[Fr(A[i][j]) for j in range(r)] + [Fr(b[i])] for i in range(r)]
    for c in range(r):
        piv = next(i for i in range(c, r) if Mx[i][c] != 0)
        Mx[c], Mx[piv] = Mx[piv], Mx[c]
        for i in range(r):
            if i != c and Mx[i][c] != 0:
                f = Mx[i][c] / Mx[c][c]; Mx[i] = [x - f * y for x, y in zip(Mx[i], Mx[c])]
    return [Mx[i][r] / Mx[i][i] for i in range(r)]


def inertia_neg(A):
    """number of negative eigenvalues of the symmetric integer matrix A: positive roots of det(xI + A), counted by
    Descartes' rule (exact for real-rooted polynomials), after removing the factor x^k (zero eigenvalues)."""
    r = len(A)
    # Faddeev-LeVerrier for det(xI - B) with B = -A: coefficients c_0 = 1, ..., c_r
    B = [[-Fr(x) for x in row] for row in A]
    Mk = [[Fr(0)] * r for _ in range(r)]; c = [Fr(1)]
    for k in range(1, r + 1):
        Mk = [[sum(B[i][t] * Mk[t][j] for t in range(r)) + (c[-1] if i == j else 0) for j in range(r)] for i in range(r)]
        BM = [[sum(B[i][t] * Mk[t][j] for t in range(r)) for j in range(r)] for i in range(r)]
        c.append(-sum(BM[i][i] for i in range(r)) / k)
    coeffs = list(c)                      # x^r + c1 x^(r-1) + ... + cr
    while coeffs and coeffs[-1] == 0: coeffs.pop()
    sg = [x > 0 for x in coeffs if x != 0]
    return sum(1 for a, b in zip(sg, sg[1:]) if a != b)


def connected(A):
    r = len(A); seen = {0}; st = [0]
    while st:
        i = st.pop()
        for j in range(r):
            if j not in seen and A[i][j] != 0: seen.add(j); st.append(j)
    return len(seen) == r


def choose_g(A):
    """(g, timelike?) for the SLP, rational g > 0. If A is connected with exactly one negative eigenvalue, take c > 0
    rational with A c < 0 (a rationalised eigenvector of the least eigenvalue = Perron vector of 2I - A) and
    g = -A c: then f' = sum c_i alpha_i has (f', alpha_j) = -g_j < 0 and (f', f') = c^T A c < 0 (timelike)."""
    r = len(A)
    generic = [1 + Fr(i * i + 1, 10007) for i in range(r)]
    if r < 3 or not connected(A) or inertia_neg(A) != 1: return generic, False
    import mpmath as mp
    digits = max(len(str(abs(x))) for row in A for x in row)
    for extra in (30, 60, 120, 240):
        with mp.workdps(extra + 3 * digits):
            E, Q = mp.eigsy(mp.matrix(A))
            k = min(range(r), key=lambda t: E[t])
            u = [Q[i, k] for i in range(r)]
            if u[0] < 0: u = [-x for x in u]
            c = []
            for x in u:
                if x <= 0: break
                m_, e_ = mp.frexp(x)                          # x = m_ 2^e_, 1/2 <= m_ < 1
                c.append(Fr(int(mp.nint(m_ * 2 ** 40)), 1) * Fr(2) ** (int(e_) - 40))
            else:
                if r >= 4:                                 # break diagram symmetries (ties); used for n >= 5 only
                    c = [x * (1 + Fr(i * i + 1, 10007 << 20)) for i, x in enumerate(c)]
                Ac = [sum(A[i][j] * c[j] for j in range(r)) for i in range(r)]
                if all(x < 0 for x in Ac): return [-x for x in Ac], True
    raise AssertionError('no timelike g found')


class Ops:
    """arithmetic for the q-positions: rational ('Q') or Z[rho] polynomials ('P')."""
    def __init__(self, st, kind):
        self.kind = kind
        if kind == 'Q':
            self.add = iadd; self.scale = iscale; self.sign = lambda x: (x > 0) - (x < 0)
        else:
            self.add = padd; self.scale = pscale; self.sign = st.sgn


class XAccelR:
    def __init__(self, od, s, runs=True, a2jump=True, check=False, fire_cap=10 ** 6, macro_cap=10 ** 6,
                 rule='slp', gmode='perron', trace=False, jstretch=True):
        self.jst = jstretch
        self.st = xalgn.XState(od, s)
        if self.st.zero: raise Zero('initial zero height')
        self.n = self.st.n; self.runs = runs; self.a2jump = a2jump; self.check = check
        self.fire_cap = fire_cap; self.macro_cap = macro_cap; self.rule = rule; self.gmode = gmode
        self.trace = [] if trace else None
        n = self.n
        self.T = [0] * n; self.E = [0] * n; self.D = [0] * n
        self.episodes = []; self.macros = 0; self.equiv = 0
        self.dprime = []          # (level, exact h_end < h_start/2 ?, ratio, finer check)
        self.maxrun = 0
        self.H0 = list(self.st.H)

    # ------------------------------------------------------------------ helpers
    def sgn(self, p): return self.st.sgn(p)

    def lt(self, a, b): return self.st.lt(a, b)

    def gain_cmp(self, c1, c2):
        R = self.st.R
        return self.sgn(psub(R.reduce(pmul(c1[0], c2[1])), R.reduce(pmul(c2[0], c1[1]))))

    def best_thick(self, I):
        st = self.st; R = st.R; n = self.n; best = None
        for a in range(len(I)):
            for b in range(a + 1, len(I)):
                i, j = I[a], I[b]; al = st.Gs[i][j]
                if al <= 0: continue
                dij = self.sgn(psub(st.H[i], st.H[j]))
                assert dij != 0, 'tie in a positive pair (impossible by Lemma 1)'
                big, small = (i, j) if dij > 0 else (j, i)
                if al == 2 and self.lt(st.H[big], pscale(st.H[small], 2)):
                    hd = psub(st.H[big], st.H[small]); k = xalgn.floor_ratio(st, st.H[small], hd)
                    delta = [st.G[big][t] - st.G[small][t] for t in range(n)]
                    b1 = [st.G[small][t] - k * delta[t] for t in range(n)]; h1 = psub(st.H[small], pscale(hd, k))
                    b2 = [delta[t] - b1[t] for t in range(n)]; h2 = psub(hd, h1)
                    if self.sgn(h1) == 0 or self.sgn(h2) == 0: raise Zero('pair')
                    cand = (R.reduce(pmul(st.H[small], st.H[big])), R.reduce(pmul(h1, h2)), 'pair',
                            (small, big, b1, h1, b2, h2, k))
                else:
                    v, hv = st.move_vec(big, small); sg = self.sgn(hv)
                    if sg == 0: raise Zero('move')
                    if sg < 0: v = [-x for x in v]; hv = pscale(hv, -1)
                    cand = (st.H[big], hv, 'move', (big, small, v, hv))
                if best is None or self.gain_cmp(cand, best) > 0: best = cand
        if best is not None and self.sgn(psub(best[0], pscale(best[1], 2))) >= 0: return best
        return None

    def do_thick(self, bt):
        st = self.st
        if bt[2] == 'pair':
            x, y, b1, h1, b2, h2, k = bt[3]; st.set_row(x, b1, h1); st.set_row(y, b2, h2); self.equiv += 2 * k + 1
        else:
            big, small, v, hv = bt[3]; st.set_row(big, v, hv); self.equiv += 1
        self.macros += 1
        if self.macros > self.macro_cap: raise Cap('macro')

    def has_pos(self, I):
        Gs = self.st.Gs
        return any(Gs[I[a]][I[b]] > 0 for a in range(len(I)) for b in range(a + 1, len(I)))

    def top(self, I):
        st = self.st; y = I[0]
        for i in I[1:]:
            if self.lt(st.H[y], st.H[i]): y = i
        return y

    def flt(self, p): return self.st.fl(p)

    # ------------------------------------------------------------------ ACCEL-R
    def run(self):
        self.rec(list(range(self.n)), 0)
        return self

    def rec(self, I, lev):
        st = self.st; last = None; prev = None; run_ep = 0
        while True:
            if not self.has_pos(I): return
            bt = self.best_thick(I)
            if bt is not None:
                self.T[lev] += 1; self.do_thick(bt); last = 'thick'; run_ep = 0
                if self.trace is not None: self.trace.append(('thick', lev, bt[2], bt[3][0], bt[3][1]))
                if prev is not None: prev['next'] = 'thick'
                continue
            if last == 'episode':
                self.D[lev] += 1; prev['next'] = 'episode'
                ok = self.sgn(psub(prev['h_start'], pscale(prev['h_end'], 2))) > 0
                self.dprime.append((lev, ok, prev['ratio'], prev['finer']))
            y = self.top(I); S = [i for i in I if i != y]; h_start = st.H[y]
            self.rec(S, lev + 1)
            ep = self.top_reduce(y, S)
            ep.update(level=lev, h_start=h_start, h_end=st.H[y], next='end')
            ep['ratio'] = round(2.0 ** max(-1000.0, st.log2(st.H[y]) - st.log2(h_start)), 6)
            # finer Lemma D' quantity: exists sigma in S, p = (y, sigma) > 0, 2 p h(y) < h(sigma)
            ep['finer'] = any(st.Gs[y][sg] > 0 and self.lt(pscale(st.H[y], 2 * st.Gs[y][sg]), st.H[sg]) for sg in S)
            self.E[lev] += 1; run_ep += 1; self.maxrun = max(self.maxrun, run_ep)
            self.episodes.append(ep); last = 'episode'; prev = ep
            if self.trace is not None:
                self.trace.append(('episode', lev, y, ep['kind'], ep['fir'], ep['ratio'],
                                   [[st.Gs[a][b] for b in I] for a in I]))

    # ------------------------------------------------------------------ SLP top reduction
    def argmin_T(self, p, q, pos, O):
        """argmin over pos of (-q_a/p_a, a)."""
        b = pos[0]
        for a in pos[1:]:
            if O.sign(O.add(O.scale(q[b], p[a]), O.scale(q[a], -p[b]))) < 0: b = a
        return b

    def top_reduce(self, y, S):
        st = self.st; r = len(S); n = self.n
        A = [[st.Gs[S[a]][S[b]] for b in range(r)] for a in range(r)]
        h = [st.H[S[a]] for a in range(r)]
        p = [st.Gs[y][S[a]] for a in range(r)]
        if self.gmode == 'h':
            O = Ops(st, 'P'); q = [pscale(h[a], -1) for a in range(r)]; tl = None
        else:
            O = Ops(st, 'Q'); g, tl = choose_g(A); q = [-x for x in g]
        Hy = st.H[y]; yv = list(st.G[y])
        rows = [st.G[S[a]] for a in range(r)]
        hmin = h[0]
        for a in range(1, r):
            if self.lt(h[a], hmin): hmin = h[a]
        X = st.log2(Hy) - st.log2(hmin) if r else 0.0
        typ = self.gram_type(A)
        ep = dict(r=r, typ=typ, X=round(X, 3), M1=0, M2=0, M3=0, M4=0, fir=0, a2walls=0, ties=0, tl=tl)
        T_cur = Fr(0)
        subsJ = [J for J in itertools.combinations(range(r), 3) if all(A[a][b] == -1 for a in J for b in J if a != b)] \
            if (r >= 4 and getattr(self, 'jst', False) and O.kind == 'Q' and self.rule == 'slp') else []
        if typ == 'A~2' and self.a2jump and self.rule == 'slp':
            res = self.a2_jump(A, h, p, q, Hy, yv, rows, O)
            if res is not None:
                p, q, Hy, yv, nw, tie = res
                if nw > 0: ep['M3'] += 1; ep['fir'] += nw; ep['a2walls'] = nw; self.macros += 1
                ep['ties'] += tie
        while True:
            pos = [a for a in range(r) if p[a] > 0]
            if not pos: ep['kind'] = 'dominant'; break
            if self.rule == 'minh':
                i = pos[0]
                for a in pos[1:]:
                    if self.lt(h[a], h[i]): i = a
            else:
                i = self.argmin_T(p, q, pos, O)
            if self.sgn(psub(Hy, pscale(h[i], p[i]))) <= 0:
                below = [a for a in range(r) if p[a] > 0 and self.sgn(psub(Hy, pscale(h[a], p[a]))) <= 0]
                ep['kind'] = 'T-thick' if any(self.lt(h[a], Hy) for a in below) else 'T-below'
                break
            m = 1; j = None
            Ti = Fr(-q[i], p[i]) if O.kind == 'Q' else None
            if subsJ and any(i in J for J in subsJ):
                p1 = pos_fire(p, i, A, iadd, iscale); q1 = pos_fire(q, i, A, O.add, O.scale)
                pos1 = [a for a in range(r) if p1[a] > 0]
                j1 = self.argmin_T(p1, q1, pos1, O) if pos1 else None
                Js = [J for J in subsJ if i in J and j1 in J]
                if Js:
                    res = None
                    for J in Js:                                  # all A~2 sub-diagrams containing i and the next node
                        rj = self.jstretch(A, h, p, q, Hy, yv, rows, J, T_cur, Ti)
                        if rj is not None and (res is None or rj[4] > res[4]): res = rj
                    if res is not None and res[4] >= 2:
                        p, q, Hy, yv, nw, T_cur = res
                        ep['M4'] += 1; ep['fir'] += nw; self.macros += 1
                        if self.macros > self.macro_cap: raise Cap('slp')
                        continue
            if self.runs and r >= 2 and self.rule == 'slp':
                p1 = pos_fire(p, i, A, iadd, iscale); q1 = pos_fire(q, i, A, O.add, O.scale)
                pos1 = [a for a in range(r) if p1[a] > 0]
                if pos1:
                    j = self.argmin_T(p1, q1, pos1, O)
                    if A[i][j] == -2: m = self.run_length(A, p, q, Hy, h, i, j, O)
            if O.kind == 'Q':
                if m == 1: T_cur = Ti
                else:
                    pm = self.state_after(A, p, i, j, m - 1, iadd, iscale); qm = self.state_after(A, q, i, j, m - 1, O.add, O.scale)
                    node = i if (m - 1) % 2 == 0 else j; T_cur = Fr(-qm[node], pm[node])
            if m == 1:
                v = p[i]; Hy = psub(Hy, pscale(h[i], v)); yv = [yv[t] - v * rows[i][t] for t in range(n)]
                p = pos_fire(p, i, A, iadd, iscale); q = pos_fire(q, i, A, O.add, O.scale)
                ep['M1'] += 1; ep['fir'] += 1
            else:
                sx, sw = self.run_cost(p, i, j, m)
                Hy = psub(psub(Hy, pscale(h[i], sx)), pscale(h[j], sw))
                yv = [yv[t] - sx * rows[i][t] - sw * rows[j][t] for t in range(n)]
                p = self.state_after(A, p, i, j, m, iadd, iscale); q = self.state_after(A, q, i, j, m, O.add, O.scale)
                ep['M2'] += 1; ep['fir'] += m
            self.macros += 1
            if self.macros > self.macro_cap or ep['M1'] > self.fire_cap: raise Cap('slp')
            if self.check: assert self.sgn(psub(Hy, st.h(yv))) == 0
        assert self.sgn(Hy) > 0
        if self.check: assert self.sgn(psub(Hy, st.h(yv))) == 0
        st.set_row(y, yv, Hy)
        if self.check: assert [st.Gs[y][S[a]] for a in range(r)] == p, 'positions'
        self.equiv += ep['fir']
        return ep

    @staticmethod
    def gram_type(A):
        r = len(A)
        if r <= 1: return 'A1' if r else '-'
        ent = sorted(-A[i][j] for i in range(r) for j in range(i + 1, r))
        if r == 2: return {0: 'A1xA1', 1: 'A2', 2: 'A~1'}.get(ent[0], 'dih%d' % ent[0])
        if r == 3:
            a, b, c = ent
            if a == b == c == 1: return 'A~2'
            if ent == [0, 0, 2]: return 'A~1xA1'
            if (a, b, c) in ((0, 0, 0), (0, 0, 1), (0, 1, 1)): return 'finite'
            if a == 0 and b == 0: return 'red'
            return 'lor'
        return 'r%d' % r

    # ---- A~1 runs (any rank)
    @staticmethod
    def state_after(A, P, x, w, m, add, scale):
        """positions after m alternating SLP firings x, w, x, ... (A_xw = -2), from P."""
        n2 = m // 2; D = add(P[x], P[w]); Q = list(P)
        Q[x] = add(P[x], scale(D, 2 * n2)); Q[w] = add(P[w], scale(D, -2 * n2))
        for k in range(len(P)):
            if k in (x, w): continue
            b = -A[x][k]; c = -A[w][k]
            if b == 0 and c == 0: continue
            Q[k] = add(add(P[k], scale(add(scale(P[x], b + 2 * c), scale(P[w], c)), n2)), scale(D, (b + c) * n2 * (n2 - 1)))
        if m % 2 == 1:
            Q = pos_fire(Q, x, A, add, scale)
        return Q

    @staticmethod
    def run_cost(p, x, w, m):
        D = p[x] + p[w]; ne = (m + 1) // 2; no = m // 2
        sx = ne * p[x] + D * ne * (ne - 1)
        sw = no * (p[w] + 2 * p[x]) + D * no * (no - 1)
        return sx, sw

    def step_ok(self, A, p, q, H, h, x, w, m, O):
        """is firing number m (m >= 1) of the alternating run x, w, x, ... an SLP firing, legal and case 1?"""
        pm = self.state_after(A, p, x, w, m, iadd, iscale)
        node = x if m % 2 == 0 else w
        if pm[node] <= 0: return False
        sx, sw = self.run_cost(p, x, w, m)
        Hm = psub(psub(H, pscale(h[x], sx)), pscale(h[w], sw))
        if self.sgn(psub(Hm, pscale(h[node], pm[node]))) <= 0: return False
        qm = self.state_after(A, q, x, w, m, O.add, O.scale)
        for k in range(len(p)):
            if k in (x, w) or pm[k] <= 0: continue
            sg = O.sign(O.add(O.scale(qm[node], pm[k]), O.scale(qm[k], -pm[node])))
            if sg < 0 or (sg == 0 and k < node): return False
        return True

    def run_length(self, A, p, q, H, h, x, w, O):
        so = lambda m: self.step_ok(A, p, q, H, h, x, w, m, O)
        if not so(1): return 1
        lo, hi = 1, 2
        while so(hi):
            lo, hi = hi, 2 * hi
            assert hi < 1 << 4000
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if so(mid): lo = mid
            else: hi = mid
        if self.check:
            for mm in sorted(set([1, 2, lo // 2, lo])):
                if 1 <= mm <= lo: assert so(mm), 'run predicate not monotone'
        return lo + 1

    # ---- A~2 jump (ug Lemma 10), at the start of a top reduction (current chamber = C, q = -g)
    def a2_jump(self, A, h, p, q, Hy, yv, rows, O):
        st = self.st; n = self.n
        d = p[0] + p[1] + p[2]
        gq = O.scale(O.add(O.add(q[0], q[1]), q[2]), -1)                       # g(delta) > 0
        w = [O.add(O.scale(q[j], d), O.scale(gq, p[j])) for j in range(3)]      # direction (times gq)
        wdir = [O.sign(w[0]), O.sign(w[1]), O.sign(O.add(w[0], w[1]))]
        if wdir == [0, 0, 0]: return None
        Sform = st.S
        delta = [rows[0][t] + rows[1][t] + rows[2][t] for t in range(n)]

        def ip(u, v): return sum(u[a] * Sform[a][b] * v[b] for a in range(n) for b in range(n) if u[a] and v[b])

        def qfloor(num, den, side):
            if O.kind == 'Q': return floor_dir_q(num / den, side)
            return floor_dir(st, num, den, side)

        def alcove_u(u, side):
            u1, u2 = u.numerator, u.denominator
            den = O.scale(gq, u2)
            nums = [O.add(O.scale(q[j], u2 + u1 * d), O.scale(gq, u1 * p[j])) for j in range(2)]
            return (qfloor(nums[0], den, side * wdir[0]), qfloor(nums[1], den, side * wdir[1]),
                    qfloor(O.add(nums[0], nums[1]), den, side * wdir[2]))

        def alcove_inf():                                           # mu_inf = p / (-d), approached from below
            x0, x1 = Fr(p[0], -d), Fr(p[1], -d)
            return (floor_dir_q(x0, -wdir[0]), floor_dir_q(x1, -wdir[1]), floor_dir_q(x0 + x1, -wdir[2]))

        def v_of(al):
            a, b, c = al
            if c == a + b + 1: bx = (a + Fr(2, 3), b + Fr(2, 3))
            else:
                assert c == a + b; bx = (a + Fr(1, 3), b + Fr(1, 3))
            a0 = round(-(2 * bx[0] + bx[1]) / 3); b0 = round(-(bx[0] + 2 * bx[1]) / 3)
            for da in range(-2, 3):
                for db in range(-2, 3):
                    aa, bb = a0 + da, b0 + db
                    x0 = bx[0] + 2 * aa - bb; x1 = bx[1] - aa + 2 * bb
                    if abs(x0) < 1 and abs(x1) < 1 and abs(x0 + x1) < 1:
                        Xp = [x0, x1, -1 - x0 - x1]
                        for wd in A2_WORDS:
                            Y = Xp
                            for i in wd: Y = pos_fire(Y, i, A, iadd, iscale)
                            if all(t < 0 for t in Y): return (aa, bb), wd
            raise AssertionError('alcove')

        def apply_v(nu, wd):
            aa, bb = nu
            nuv = [aa * rows[0][t] + bb * rows[1][t] for t in range(n)]
            xnu = aa * p[0] + bb * p[1]; nn = 2 * (aa * aa - aa * bb + bb * bb)
            coef = xnu - (nn // 2) * d
            yn = [yv[t] - d * nuv[t] + coef * delta[t] for t in range(n)]        # t_{-nu} y
            for i in wd:                                                         # w^{-1} y
                pi = ip(yn, rows[i]); yn = [yn[t] - pi * rows[i][t] for t in range(n)]
            return yn

        def H_of(al):
            nu, wd = v_of(al); yn = apply_v(nu, wd)
            return st.h(yn), yn, nu, wd

        def nwalls(al1, al2): return sum(abs(s1 - s2) for s1, s2 in zip(al1, al2))

        C0 = (-1, -1, -1)
        if d < 0:
            al_end = alcove_inf(); Hn, yn, nu, wd = H_of(al_end)
            if self.sgn(Hn) > 0:
                return self.a2_finish(A, q, gq, yn, Hn, nu, wd, rows, nwalls(al_end, C0), 0, O, p)
            ulo, uhi, al_hi = Fr(0), Fr(1, -d), al_end
        else:
            u = Fr(1)
            while True:
                al = alcove_u(u, 1)
                if self.sgn(H_of(al)[0]) <= 0: break
                u *= 2
                assert u < 1 << 4000
            ulo, uhi, al_hi = (u / 2 if u > 1 else Fr(0)), u, al
        al_lo = alcove_u(ulo, 1) if ulo > 0 else C0
        tie = 0; it = 0
        while nwalls(al_lo, al_hi) > 1:
            it += 1
            if nwalls(al_lo, al_hi) <= 3 and self.a2_tie(al_lo, al_hi, q, gq, p, d, O):
                tie = 1; break
            um = (ulo + uhi) / 2; al = alcove_u(um, 1)
            if self.sgn(H_of(al)[0]) > 0: ulo, al_lo = um, al
            else: uhi, al_hi = um, al
            assert it < 100000
        if al_lo == C0: return None
        Hn, yn, nu, wd = H_of(al_lo)
        return self.a2_finish(A, q, gq, yn, Hn, nu, wd, rows, nwalls(al_lo, C0), tie, O, p)

    def a2_tie(self, al1, al2, q, gq, p, d, O):
        """do all walls separating the two alcoves cross the segment at one parameter u?"""
        us = []
        for fam in range(3):
            lo, hi = sorted((al1[fam], al2[fam]))
            qa = q[fam] if fam < 2 else O.add(q[0], q[1]); pa = p[fam] if fam < 2 else p[0] + p[1]
            for k in range(lo + 1, hi + 1):
                us.append((O.add(O.scale(gq, k), O.scale(qa, -1)), O.add(O.scale(qa, d), O.scale(gq, pa))))
        if O.kind == 'Q':
            vals = [a / b for a, b in us]; return all(v == vals[0] for v in vals)
        R = self.st.R
        return all(self.sgn(psub(R.reduce(pmul(us[0][0], u[1])), R.reduce(pmul(u[0], us[0][1])))) == 0 for u in us[1:])

    def a2_finish(self, A, q, gq, yn, Hn, nu, wd, rows, nw, tie, O, p_old):
        st = self.st; n = self.n
        aa, bb = nu
        sh = [2 * aa - bb, -aa + 2 * bb, -(aa + bb)]               # (sigma_j, nu)
        qn = [O.add(q[j], O.scale(gq, sh[j])) for j in range(3)]     # q o t_nu (level -gq)
        for i in wd: qn = pos_fire(qn, i, A, O.add, O.scale)
        Sform = st.S
        pn = [sum(yn[a] * Sform[a][b] * rows[j][b] for a in range(n) for b in range(n)) for j in range(3)]
        if self.check:                                               # p o v by the position action
            d = sum(p_old); pv = [p_old[j] - sh[j] * d for j in range(3)]
            for i in wd: pv = pos_fire(pv, i, A, iadd, iscale)
            assert pv == pn, 'A~2 positions'
        assert self.sgn(Hn) > 0
        return pn, qn, Hn, yn, nw, tie


    # ---- maximal SLP stretch inside v W_J C, J of type A~2 inside S of any rank (rational q only)
    def jstretch(self, A, h, p, q, Hy, yv, rows, J, T0, T1):
        """lambda_T in the current chamber for T in [T0, T1]. Returns (p, q, Hy, yv, walls, T_end) for the last chamber
        v u C (u in W_J) met by the segment inside the convex region v W_J C with positive height, or None."""
        st = self.st; r = len(A); n = self.n; a, b, c = J; K = [k for k in range(r) if k not in J]
        lp = p[a] + p[b] + p[c]; lq = q[a] + q[b] + q[c]
        AJ = [[A[x][yy] for yy in J] for x in J]
        delta = [rows[a][t] + rows[b][t] + rows[c][t] for t in range(n)]
        Sform = st.S
        sg = lambda x: (x > 0) - (x < 0)

        def ip(u_, v_): return sum(u_[x] * Sform[x][z] * v_[z] for x in range(n) for z in range(n) if u_[x] and v_[z])

        def alc_mu(mu, dirs, side):
            return (floor_dir_q(mu[0], side * dirs[0]), floor_dir_q(mu[1], side * dirs[1]), floor_dir_q(mu[0] + mu[1], side * dirs[2]))

        def alcove(T):
            L = -(lq + T * lp)
            P = [q[x] + T * p[x] for x in (a, b)]
            mu = [P[0] / L, P[1] / L]
            d0 = p[a] * L + P[0] * lp; d1 = p[b] * L + P[1] * lp
            return alc_mu(mu, [sg(d0), sg(d1), sg(d0 + d1)], 1)

        def v_of(al):
            a_, b_, c_ = al
            if c_ == a_ + b_ + 1: bx = (a_ + Fr(2, 3), b_ + Fr(2, 3))
            else:
                assert c_ == a_ + b_; bx = (a_ + Fr(1, 3), b_ + Fr(1, 3))
            a0 = round(-(2 * bx[0] + bx[1]) / 3); b0 = round(-(bx[0] + 2 * bx[1]) / 3)
            for da in range(-2, 3):
                for db in range(-2, 3):
                    aa, bb = a0 + da, b0 + db
                    x0 = bx[0] + 2 * aa - bb; x1 = bx[1] - aa + 2 * bb
                    if abs(x0) < 1 and abs(x1) < 1 and abs(x0 + x1) < 1:
                        Xp = [x0, x1, -1 - x0 - x1]
                        for wd in A2_WORDS:
                            Y = Xp
                            for i_ in wd: Y = pos_fire(Y, i_, AJ, iadd, iscale)
                            if all(t < 0 for t in Y): return (aa, bb), wd
            raise AssertionError('alcove')

        def act(P, nu, wd):
            """P o (t_nu w) for a full position vector P (any field)."""
            aa, bb = nu; lJ = P[a] + P[b] + P[c]; nn2 = aa * aa - aa * bb + bb * bb
            Pn = list(P)
            Pn[a] = P[a] - (2 * aa - bb) * lJ; Pn[b] = P[b] - (-aa + 2 * bb) * lJ; Pn[c] = P[c] - (-aa - bb) * lJ
            for k in K:
                dk = A[k][a] + A[k][b] + A[k][c]
                Pn[k] = P[k] + dk * (aa * P[a] + bb * P[b]) - (aa * A[k][a] + bb * A[k][b] + nn2 * dk) * lJ
            for i_ in wd: Pn = pos_fire(Pn, J[i_], A, iadd, iscale)
            return Pn

        def ynew(nu, wd):
            aa, bb = nu; nn2 = aa * aa - aa * bb + bb * bb
            nuv = [aa * rows[a][t] + bb * rows[b][t] for t in range(n)]
            coef = (aa * p[a] + bb * p[b]) - nn2 * lp
            yn = [yv[t] - lp * nuv[t] + coef * delta[t] for t in range(n)]
            for i_ in wd:
                pi = ip(yn, rows[J[i_]]); yn = [yn[t] - pi * rows[J[i_]][t] for t in range(n)]
            return yn

        cache = {}

        def info(al):
            if al not in cache:
                nu, wd = v_of(al); yn = ynew(nu, wd); cache[al] = (nu, wd, yn, st.h(yn))
            return cache[al]

        def pred(T):
            if lq + T * lp >= 0: return False, None
            al = alcove(T); nu, wd, yn, Hn = info(al)
            PT = act([q[x] + T * p[x] for x in range(r)], nu, wd)
            if any(PT[k] > 0 for k in K): return False, al
            return self.sgn(Hn) > 0, al

        def nwalls(x1, x2): return sum(abs(s1 - s2) for s1, s2 in zip(x1, x2))

        C0 = (-1, -1, -1)
        # parametrise the segment by u >= 0 with T(u) = T0 + u g/(1 + u d), g = -level(T0) > 0, d = lp: then the
        # normalised J-point moves affinely in u (no accumulation of crossings near the level-0 time)
        g0 = -(lq + T0 * lp); d0 = lp
        if g0 <= 0: return None
        Tof = lambda u: T0 + u * g0 / (1 + u * d0)
        s1 = T1 - T0
        u1 = s1 / (g0 - s1 * d0) if g0 - s1 * d0 > 0 else None
        if u1 is None or u1 <= 0: return None
        ulo = u1 / 2
        ok, al = pred(Tof(ulo))                          # inside the current chamber
        if not ok: return None
        al_lo = al; end = None
        if lp < 0:                                        # the J-walk converges as T -> infinity
            mu = [Fr(p[a], -lp), Fr(p[b], -lp)]
            dd0 = q[a] * lp - p[a] * lq; dd1 = q[b] * lp - p[b] * lq
            al_inf = alc_mu(mu, [sg(dd0), sg(dd1), sg(dd0 + dd1)], -1)
            nu, wd, yn, Hn = info(al_inf)
            pu = act(p, nu, wd); qu = act(q, nu, wd)
            if self.sgn(Hn) > 0 and all(pu[k] < 0 or (pu[k] == 0 and qu[k] <= 0) for k in K):
                end = (al_inf, None)
        if end is None:
            umax = Fr(1, -d0) if d0 < 0 else None
            uhi = 2 * ulo; it = 0
            while True:
                if umax is not None and uhi >= umax: uhi = (ulo + umax) / 2
                ok, al = pred(Tof(uhi))
                if not ok: al_hi = al; break
                ulo, al_lo = uhi, al; uhi = 2 * uhi; it += 1
                if it > 20000:
                    if getattr(self, 'dbg', False): print('jst: doubling limit')
                    return None
            it = 0
            while True:
                it += 1
                if al_hi is not None and (nwalls(al_lo, al_hi) == 0 or (nwalls(al_lo, al_hi) == 1 and self.sgn(info(al_hi)[3]) <= 0)):
                    break
                if it > 4000: break
                um = (ulo + uhi) / 2; ok, al = pred(Tof(um))
                if ok: ulo, al_lo = um, al
                else: uhi, al_hi = um, al
            end = (al_lo, Tof(ulo))
        Tlo = Tof(ulo)
        al, Tend = end
        nw = nwalls(al, C0)
        if getattr(self, 'dbg', False): print('jst: end', al, 'nw', nw, 'Tend-T0', float(Tend - T0) if Tend is not None else None)
        if nw == 0: return None
        nu, wd, yn, Hn = info(al)
        pn = act(p, nu, wd); qn = act(q, nu, wd)
        if self.check:
            assert pn == [ip(yn, rows[x]) for x in range(r)], 'J-stretch positions'
            assert self.sgn(Hn) > 0
        if Tend is None:                                  # stretched to infinity: any T beyond the last crossing
            Tend = Tlo
        return pn, qn, Hn, yn, nw, Tend


def run_plain(od, s, N_cap=10 ** 7, E_cap=None):
    return M.descent(od, s, N_cap, E_cap or 10 ** 400)


def same_end(G1, G2):
    return sorted(map(tuple, G1)) == sorted(map(tuple, G2))
