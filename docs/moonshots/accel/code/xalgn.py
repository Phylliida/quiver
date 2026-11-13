"""Exact ACCEL (thick/thin accelerated descent) in Q(rho) arithmetic (the solver's Rho / integer polynomials).

Every operation on the basis is a composition of moves gamma_i -> +-s_{gamma_j}(gamma_i); heights are compared
exactly. Correctness of the end (obtuse => Pi_phi) does not depend on the jump rules; the rank-3 analysis
(Theorem R3 in NOTES.md) uses: THICK = macro-move with gain >= 2; THIN = bottom-up move; dihedral JUMP = maximal
initial segment of thin alternating moves, computed exactly (first_fail on quadratics in the period index)."""
import sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
from fractions import Fraction
from math import floor

padd, psub, pscale, pmul, lin = M.padd, M.psub, M.pscale, M.pmul, M.lin


class XState:
    def __init__(self, od, s, G0=None):
        R = od.R; n = od.n; self.R = R; self.n = n; self.S = M.sym(od.U)
        a, b = s.numerator, s.denominator
        self.Phi = [R.reduce(padd(pscale(od.lp[k], a * a), pscale(od.lm[k], b * b))) for k in range(n)]
        self.G = [r[:] for r in (G0 or M.identity(n))]
        self.H = [self.h(v) for v in self.G]
        self.zero = False
        for i in range(n):
            sg = R.sign(self.H[i])
            if sg == 0: self.zero = True
            if sg < 0: self.G[i] = [-x for x in self.G[i]]; self.H[i] = pscale(self.H[i], -1)
        self.Gs = M.mat_mul(M.mat_mul(self.G, self.S), M.transpose(self.G))

    def h(self, v): return self.R.reduce(lin(v, self.Phi))
    def sgn(self, p): return self.R.sign(p)
    def lt(self, p, q): return self.R.sign(psub(q, p)) > 0
    def fl(self, p):
        lo, hi = self.R.bounds(self.R.reduce(p)); return float((lo + hi) / 2)
    def log2(self, p):
        """log2 of p(rho) > 0 (to ~1e-6 relative accuracy of the value)."""
        import math
        while True:
            lo, hi = self.R.bounds(self.R.reduce(p))
            if lo > 0 and (hi - lo) * 1000000 < lo: break
            self.R.refine()
        x = (lo + hi) / 2
        return math.log2(x.numerator) - math.log2(x.denominator)

    def pairing(self, v, j):
        n = self.n; S = self.S; g = self.G[j]
        return sum(v[a] * S[a][b] * g[b] for a in range(n) for b in range(n))

    def set_row(self, i, v, hv=None):
        n = self.n; S = self.S
        if hv is None: hv = self.h(v)
        if self.sgn(hv) < 0: v = [-x for x in v]; hv = pscale(hv, -1)
        Sv = [sum(S[a][b] * v[b] for b in range(n)) for a in range(n)]
        self.G[i] = v; self.H[i] = hv
        for k in range(n):
            val = sum(self.G[k][a] * Sv[a] for a in range(n)); self.Gs[i][k] = val; self.Gs[k][i] = val
        self.Gs[i][i] = 2

    def move_vec(self, i, j):
        al = self.Gs[i][j]
        v = [self.G[i][k] - al * self.G[j][k] for k in range(self.n)]
        return v, psub(self.H[i], pscale(self.H[j], al))


def floor_ratio(st, p, q):
    """floor(p(rho)/q(rho)) for q > 0, exactly."""
    R = st.R
    while True:
        plo, phi = R.bounds(R.reduce(p)); qlo, qhi = R.bounds(R.reduce(q))
        if qlo > 0:
            c = [plo / qlo, plo / qhi, phi / qlo, phi / qhi]
            k0, k1 = floor(min(c)), floor(max(c))
            if k0 == k1: k = k0; break
            if k1 - k0 <= 2:
                for k in range(k1, k0 - 1, -1):
                    if st.sgn(psub(p, pscale(q, k))) >= 0: break
                break
        R.refine()
    assert st.sgn(psub(p, pscale(q, k))) > 0 and st.sgn(psub(p, pscale(q, k + 1))) < 0
    return k


def _search_first(pred, lo, hint):
    """least i >= lo with pred(i), for pred monotone (False ... False True ... True); doubling then bisection."""
    if pred(lo): return lo
    hi = max(lo + 1, hint)
    while not pred(hi):
        lo = hi; hi = 2 * hi
        assert hi < 1 << 2000
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if pred(mid): hi = mid
        else: lo = mid
    return hi


def first_fail(st, fval):
    """least integer i >= 0 with f(i) <= 0, where fval(i) is the Q(rho)-polynomial value of a quadratic f(i);
    None if f(i) > 0 for all i >= 0. Uses the linear discrete derivative d(i) = f(i+1) - f(i)."""
    sg = st.sgn
    if sg(fval(0)) <= 0: return 0
    d = lambda i: psub(fval(i + 1), fval(i))
    e1 = sg(psub(d(1), d(0)))
    if e1 >= 0:                                    # convex or linear
        if sg(d(0)) >= 0: return None              # non-decreasing on [0, inf)
        if e1 == 0:                                # strictly decreasing linear
            return _search_first(lambda i: sg(fval(i)) <= 0, 0, 4)
        v = _search_first(lambda i: sg(d(i)) >= 0, 0, 4)     # f decreasing on [0, v]
        if sg(fval(v)) > 0: return None
        return _search_first(lambda i: sg(fval(i)) <= 0, 0, max(1, v))
    v = _search_first(lambda i: sg(d(i)) < 0, 0, 4)          # concave: increasing on [0, v], decreasing after
    return _search_first(lambda i: sg(fval(i)) <= 0, v, 2 * v + 2)


def dihedral_jump(st, y, r0, r1, min_J=4):
    """reduce row y alternately by rows r0, r1 ((r0, r1) = -2, both fixed), performing the maximal initial segment
    of thin steps j = 0, 1, ...: A_j >= 1 and 2 A_j h(r_j) < h(t_j), where A_j = A_0 + j (y, r0 + r1) is the pairing
    used at step j and t_j the vector before step j. Returns the number J of single moves performed."""
    n = st.n; v = st.G[y]; A0 = st.Gs[y][r0]; D = st.Gs[y][r0] + st.Gs[y][r1]
    if A0 < 1: return 0
    hy, h0, h1 = st.H[y], st.H[r0], st.H[r1]
    def P0(J):  # sum_{j<J, j even} A_j
        m = (J + 1) // 2; return m * A0 + D * m * (m - 1)
    def P1(J):  # sum_{j<J, j odd} A_j
        m = J // 2; return m * A0 + D * m * m
    def ht(J): return psub(psub(hy, pscale(h0, P0(J))), pscale(h1, P1(J)))
    cands = []
    if D < 0: cands.append((A0 - 1) // (-D) + 1)                  # first j with A_j <= 0
    for par in (0, 1):
        hr = h0 if par == 0 else h1
        f = first_fail(st, lambda i, par=par, hr=hr: psub(ht(2 * i + par), pscale(hr, 2 * (A0 + (2 * i + par) * D))))
        if f is not None: cands.append(2 * f + par)
    assert cands, 'dihedral reduction does not stop'
    J = min(cands)
    if J < min_J: return 0
    t = [v[a] - P0(J) * st.G[r0][a] - P1(J) * st.G[r1][a] for a in range(n)]
    hv = ht(J); assert st.sgn(hv) > 0
    st.set_row(y, t, hv)
    return J


def refl_matrix(st, x):
    n = st.n; Sx = [sum(st.S[a][b] * x[b] for b in range(n)) for a in range(n)]
    return [[(a == b) - Sx[a] * x[b] for b in range(n)] for a in range(n)]


def single_vector_jump(st, i, refl_idx):
    """row i was just reflected periodically by the fixed rows refl_idx (one period). If v N^3 = 0 for
    g = prod of the reflections (v -> v g), jump v -> v g^R with R found by doubling/bisection on the admissibility
    of period R-1 (all firings: positive pairing, height decreasing and positive). Exact; -> single moves saved."""
    n = st.n; g = M.identity(n)
    for s_ in refl_idx: g = M.mat_mul(g, refl_matrix(st, st.G[s_]))
    N = [[g[a][b] - (a == b) for b in range(n)] for a in range(n)]
    N2 = M.mat_mul(N, N); v0 = st.G[i]
    if any(sum(v0[a] * x for a, x in enumerate(col)) for col in M.transpose(M.mat_mul(N2, N))): return 0
    def at(r):
        return [v0[b] + sum(v0[a] * (r * N[a][b] + r * (r - 1) // 2 * N2[a][b]) for a in range(n)) for b in range(n)]
    def period_ok(v):
        hv = st.h(v)
        for s_ in refl_idx:
            p = st.pairing(v, s_)
            if p <= 0: return False
            v = [v[a] - p * st.G[s_][a] for a in range(n)]; h2 = st.h(v)
            if not (st.sgn(h2) > 0 and st.lt(h2, hv)): return False
            hv = h2
        return True
    if not period_ok(at(0)) or not period_ok(at(1)): return 0
    lo, hi = 1, 2
    while period_ok(at(hi)): lo, hi = hi, 2 * hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if period_ok(at(mid)): lo = mid
        else: hi = mid
    R = lo + 1; v = at(R); st.set_row(i, v)
    return R * len(refl_idx)


def accel(od, s, N_cap=10 ** 6, trace=False, jumps=True, P_max=None):
    """exact ACCEL at the order od (type 'wild') towards s lam_+ + lam_-/s. -> dict(kind, it, thick, thin, jump,
    pairred, G, trace)."""
    st = XState(od, s); n = st.n; R = st.R
    out = dict(it=0, thick=0, thin=0, jump=0, pairred=0, equiv=0)
    if st.zero: out.update(kind='zero', G=st.G); return out
    tr = []; hist = []; P_max = P_max or 2 * n
    while out['it'] < N_cap:
        pos = [(i, j) for i in range(n) for j in range(i + 1, n) if st.Gs[i][j] > 0]
        if not pos: out['kind'] = 'obtuse'; break
        best = None       # (num, den, kind, data): gain = num/den
        for (i, j) in pos:
            big, small = (i, j) if st.lt(st.H[j], st.H[i]) else (j, i)
            al = st.Gs[i][j]
            if al == 2 and st.lt(st.H[big], pscale(st.H[small], 2)):
                hd = psub(st.H[big], st.H[small]); k = floor_ratio(st, st.H[small], hd)
                delta = [st.G[big][a] - st.G[small][a] for a in range(n)]
                b1 = [st.G[small][a] - k * delta[a] for a in range(n)]; h1 = psub(st.H[small], pscale(hd, k))
                b2 = [delta[a] - b1[a] for a in range(n)]; h2 = psub(hd, h1)
                cand = (R.reduce(pmul(st.H[small], st.H[big])), R.reduce(pmul(h1, h2)), 'pair', (small, big, b1, h1, b2, h2, k))
            else:
                v, hv = st.move_vec(big, small)
                if st.sgn(hv) < 0: v = [-x for x in v]; hv = pscale(hv, -1)
                cand = (st.H[big], hv, 'move', (big, small, v, hv))
            if best is None or st.sgn(psub(R.reduce(pmul(cand[0], best[1])), R.reduce(pmul(best[0], cand[1])))) > 0:
                best = cand
        if st.sgn(psub(best[0], pscale(best[1], 2))) >= 0:             # THICK
            out['it'] += 1; out['thick'] += 1; hist = []
            if best[2] == 'pair':
                x, y, b1, h1, b2, h2, k = best[3]
                st.set_row(x, b1, h1); st.set_row(y, b2, h2); out['pairred'] += 1; out['equiv'] += 2 * k + 1
                if trace: tr.append(('pair', x, y, k))
            else:
                big, small, v, hv = best[3]; st.set_row(big, v, hv); out['equiv'] += 1
                if trace: tr.append(('thick', big, small))
            continue
        # THIN: bottom-up
        cands = []
        for (i, j) in pos:
            big, small = (i, j) if st.lt(st.H[j], st.H[i]) else (j, i)
            cands.append((big, small))
        import functools
        def cmp(a, b):
            if a[0] == b[0]: return 0
            return -1 if st.lt(st.H[a[0]], st.H[b[0]]) else 1
        cands.sort(key=functools.cmp_to_key(cmp))
        y, x = cands[0]
        done = False
        if jumps:
            for s2 in range(n):
                if s2 in (x, y) or st.Gs[x][s2] != -2: continue
                if not (st.lt(st.H[s2], st.H[y]) and st.lt(st.H[x], st.H[y])): continue
                J = dihedral_jump(st, y, x, s2)
                if J > 0:
                    out['it'] += 1; out['jump'] += 1; out['equiv'] += J; done = True
                    if trace: tr.append(('jump', y, x, s2, J))
                    break
        if done: hist = []; continue
        v, hv = st.move_vec(y, x); st.set_row(y, v, hv)
        out['it'] += 1; out['thin'] += 1; out['equiv'] += 1
        if trace: tr.append(('thin', y, x))
        if hist and (hist[-1][0] != y or any(m_[0] == x for m_ in hist)): hist = []
        hist.append((y, x))
        if jumps:
            for p_ in range(1, P_max + 1):
                if len(hist) >= 2 * p_ and [m_[1] for m_ in hist[-p_:]] == [m_[1] for m_ in hist[-2 * p_:-p_]]:
                    me = single_vector_jump(st, y, [m_[1] for m_ in hist[-p_:]])
                    if me:
                        out['it'] += 1; out['jump'] += 1; out['equiv'] += me; hist = []
                        if trace: tr.append(('vjump', y, p_, me))
                    break
    else:
        out['kind'] = 'cap'
    out['G'] = st.G; out['trace'] = tr
    return out
