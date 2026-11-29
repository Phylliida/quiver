"""REDUCE(y, S): the round-9 phase strategy for the height-bounded numbers game (proof of Conjecture UG,
prover-logs-8 §1; STOPPING-CONDITION.md Part A.4).  Exact arithmetic throughout.

Game data: A (r x r symmetric GCM, ints), positions p (ints), heights h[sigma] > 0 and H = h(y) > 0 in any ordered
ring supplied through an `ops` object (IntOps for ints/Fractions, RhoOps for Z[rho] heights of the frame setting).
A firing at sigma (allowed iff p_sigma > 0 and H - p_sigma h_sigma > 0) maps p -> p - p_sigma A[sigma],
H -> H - p_sigma h_sigma; we also accumulate c[sigma] += p_sigma, so that y_end = y_start - sum_sigma c_sigma sigma.

T-position: all p <= 0 ('dom'), or some sigma with p_sigma > 0 and p_sigma h_sigma >= H ('T').

Strategy (one iteration of the outer loop = one phase):
    P := {};  loop: if T: stop.  i := least sigma with p_sigma > 0; fire i; P += {i}  [1 step]
                    if G|P not psd: end phase (reset)
                    C := component of i in G|P
                    finite: fire least positive node of C, T-check before each, until none positive  [1 step each]
                    affine: AFFINE_MACRO on C  [1 step]; if T: stop.

AFFINE_MACRO variants:
  'closed'     : prover-logs-8 §4.  The ray f_i(x(t)) = (1+lt) g_i - t p_i (g in the open fundamental alcove,
                 sum_i c_i g_i = 1, c = marks, l = level = sum c_i p_i) in the alcove model of W_C.  It is the
                 straight-line play lambda_T = f' + T y restricted to C, f'-positions -g, with t = T/(1 - lT).
                 State at a generic t: alcove located by rounding in the root lattice of the finite part + folding
                 (ugr affine.AffineBlock.locate), group element applied to all r positions and to the height by
                 Kac's translation formula (AffineBlock.apply).  Crossing counts: floor sums over the |Phi+| wall
                 progressions alpha(x) = m.  First T: exponential search + bisection on t (the predicate
                 'H <= 0 or T' is monotone along the play), then the last few crossing times are enumerated
                 exactly.  A packet (several walls crossed at the same t at the critical crossing) raises Packet;
                 the caller re-chooses g (any allowed play on C is admissible in the strategy).
  'naive-slp'  : the same play (same g) one firing at a time (firing cap) -- for validating 'closed'.
  'naive-least': fire the least positive node of C one at a time (firing cap).
  'both'       : run 'closed' and 'naive-slp' with the same g from the same state; assert identical endpoints.
"""
import sys, random
from fractions import Fraction as Fr
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/ugr/code')
from affine import AffineBlock          # closed-form W_J action (rounding, fold, Kac translation), exact


class Packet(Exception):
    pass


class Tie(Exception):
    pass


class Cap(Exception):
    pass


class Illegal(Exception):
    pass


class IntOps:
    kind = 'int'
    @staticmethod
    def sign(x): return (x > 0) - (x < 0)
    @staticmethod
    def add(a, b): return a + b
    @staticmethod
    def sub(a, b): return a - b
    @staticmethod
    def scale(a, k): return a * k
    @staticmethod
    def flt(a): return float(a)


INT = IntOps()


# ---------------------------------------------------------------------------------------------- exact linear algebra
def inertia(A):
    """(n_plus, n_minus, n_zero) of a symmetric rational matrix, exact (symmetric Gaussian elimination)."""
    n = len(A)
    M = [[Fr(A[i][j]) for j in range(n)] for i in range(n)]
    pos = neg = 0
    idx = list(range(n))
    while idx:
        piv = next((i for i in idx if M[i][i] != 0), None)
        if piv is None:
            pair = next(((i, j) for i in idx for j in idx if i < j and M[i][j] != 0), None)
            if pair is None:
                break
            i, j = pair
            for k in range(n):
                M[i][k] += M[j][k]
            for k in range(n):
                M[k][i] += M[k][j]
            continue
        d = M[piv][piv]
        if d > 0:
            pos += 1
        else:
            neg += 1
        idx.remove(piv)
        for i in idx:
            f = M[i][piv] / d
            if f:
                for k in idx:
                    M[i][k] -= f * M[piv][k]
        for i in idx:
            M[piv][i] = M[i][piv] = Fr(0)
    return pos, neg, n - pos - neg


def finite_pos_roots(A, C):
    """number of positive roots of the finite-type (simply laced) diagram A|C."""
    C = list(C)
    n0 = len(C)
    A0 = [[A[i][j] for j in C] for i in C]
    simple = [tuple(int(k == i) for k in range(n0)) for i in range(n0)]
    roots = set(simple)
    fr = list(simple)
    while fr:
        new = []
        for a in fr:
            for i in range(n0):
                pr = sum(a[k] * A0[k][i] for k in range(n0))
                if pr < 0:
                    b = tuple(a[k] - pr * (k == i) for k in range(n0))
                    if b not in roots:
                        roots.add(b)
                        new.append(b)
        fr = new
        if len(roots) > 10 ** 5:
            raise AssertionError('not finite type')
    return len(roots)


# ---------------------------------------------------------------------------------------------- game primitives
class Game:
    """mutable game state; heights in the ring of `ops`."""
    __slots__ = ('A', 'r', 'h', 'ops', 'p', 'H', 'c', 'firings')

    def __init__(self, A, p, h, H, ops=INT):
        self.A = A
        self.r = len(A)
        self.h = list(h)
        self.ops = ops
        self.p = list(p)
        self.H = H
        self.c = [0] * len(A)
        self.firings = 0

    def tpos(self):
        """None if not a T-position, else 'dom' or 'T'."""
        p = self.p
        if all(x <= 0 for x in p):
            return 'dom'
        o = self.ops
        for s in range(self.r):
            if p[s] > 0 and o.sign(o.sub(o.scale(self.h[s], p[s]), self.H)) >= 0:
                return 'T'
        return None

    def fire(self, i):
        d = self.p[i]
        o = self.ops
        if d <= 0:
            raise Illegal('fire at nonpositive node')
        Hn = o.sub(self.H, o.scale(self.h[i], d))
        if o.sign(Hn) <= 0:
            raise Illegal('firing makes height nonpositive')
        Ai = self.A[i]
        p = self.p
        for k in range(self.r):
            if Ai[k]:
                p[k] -= d * Ai[k]
        self.H = Hn
        self.c[i] += d
        self.firings += 1
        return d

    def snapshot(self):
        return (list(self.p), self.H, list(self.c), self.firings)

    def restore(self, s):
        self.p, self.H, self.c, self.firings = list(s[0]), s[1], list(s[2]), s[3]


def tpos_of(A, h, ops, p, H):
    if all(x <= 0 for x in p):
        return 'dom'
    for s in range(len(p)):
        if p[s] > 0 and ops.sign(ops.sub(ops.scale(h[s], p[s]), H)) >= 0:
            return 'T'
    return None


# ---------------------------------------------------------------------------------------------- affine macro
class AffMacro:
    def __init__(self, A, C):
        self.A = A
        self.r = len(A)
        self.C = sorted(C)
        self.blk = AffineBlock(A, self.C)
        self.marks = self.blk.c                 # dict j -> mark
        self.J0 = self.blk.J0
        self.roots = self.blk.pos_roots         # coefficient tuples over J0
        n0 = len(self.J0)
        A0 = [[Fr(A[i][j]) for j in self.J0] for i in self.J0]
        inv = []
        for k in range(n0):                     # columns of A0^{-1}
            e = [Fr(int(i == k)) for i in range(n0)]
            from affine import solve_fr
            inv.append(solve_fr(A0, e))
        self.A0inv = [[inv[k][i] for k in range(n0)] for i in range(n0)]

    def locate(self, mu):
        """u = (b, word) with u^{-1} lam in the closed fundamental chamber of W_C, for lam with positions mu
        (full length r) at level -1 on C; convention of AffineBlock.apply: u^{-1} = s_word[-1]...s_word[0] t_{-b}.
        Rounding in the root (= coroot) lattice of the finite part, then fold by the numbers game on the
        normalised point (each fold firing crosses one separating wall; prover-logs-8 §4)."""
        A = self.A
        C = self.C
        J0 = self.J0
        nu = [mu[j] for j in J0]
        y = [sum(row[k] * nu[k] for k in range(len(nu))) for row in self.A0inv]
        b = [-round(t) for t in y]
        m = {j: mu[j] for j in C}
        for k, j in enumerate(J0):
            if b[k]:
                Aj = A[j]
                for i in C:
                    if Aj[i]:
                        m[i] += b[k] * Aj[i]
        word = []
        while True:
            j = next((j for j in C if m[j] > 0), None)
            if j is None:
                break
            v = m[j]
            Aj = A[j]
            for i in C:
                if Aj[i]:
                    m[i] -= v * Aj[i]
            word.append(j)
            if len(word) > 10 ** 6:
                raise AssertionError('fold did not terminate')
        return (b, word)

    # ---- random generic interior point of the fundamental alcove
    def draw_g(self, rng):
        raw = {j: Fr(rng.randint(10 ** 6, 2 * 10 ** 6)) for j in self.C}
        s = sum(self.marks[j] * raw[j] for j in self.C)
        return {j: raw[j] / s for j in self.C}

    # ---- naive restricted SLP (same play as 'closed' with the same g)
    def naive(self, G, g, order='slp', cap=10 ** 6):
        A = self.A
        C = self.C
        q = {j: -g[j] for j in C}
        n = 0
        while True:
            if G.tpos():
                return n
            pos = [j for j in C if G.p[j] > 0]
            if not pos:
                return n
            if order == 'least':
                j = pos[0]
            else:
                j = pos[0]
                tie = False
                for k in pos[1:]:
                    # compare -q_k/p_k with -q_j/p_j
                    lhs = -q[k] * G.p[j]
                    rhs = -q[j] * G.p[k]
                    if lhs < rhs:
                        j = k
                        tie = False
                    elif lhs == rhs:
                        tie = True
                if tie:
                    raise Tie('naive SLP tie')
            if order != 'least':
                qj = q[j]
                for k in C:
                    if A[j][k]:
                        q[k] -= qj * A[j][k]
            G.fire(j)
            n += 1
            if n > cap:
                raise Cap('naive affine macro cap')

    # ---- closed form
    def closed(self, G, g, enum=48, stats=None):
        """returns number of firings; modifies G in place."""
        A = self.A
        r = self.r
        C = self.C
        J0 = self.J0
        ops = G.ops
        h = G.h
        if G.tpos():
            return 0
        if not any(G.p[j] > 0 for j in C):
            return 0
        p0 = list(G.p)
        H0 = G.H
        l = sum(self.marks[j] * p0[j] for j in C)
        gJ0 = [g[j] for j in J0]
        pJ0 = [p0[j] for j in J0]
        rd = []                                   # per root: (a0 = alpha(g) in (0,1), sigma = alpha(p) - l alpha(g))
        for a in self.roots:
            a0 = sum(ak * gk for ak, gk in zip(a, gJ0))
            ap = sum(ak * pk for ak, pk in zip(a, pJ0))
            rd.append((a0, ap - l * a0))
        t_end = Fr(-1, l) if l < 0 else None
        if stats is not None:
            key = 'l<0' if l < 0 else ('l=0' if l == 0 else 'l>0')
            stats[key] = stats.get(key, 0) + 1

        def count(t, strict=False):
            """number of walls crossed at times in (0, t] (in (0, t) if strict)."""
            tot = 0
            for a0, sg in rd:
                if sg > 0:
                    v = t * sg - a0                # walls at v = m >= 0
                    if v >= 0:
                        f = v.numerator // v.denominator
                        if strict and f == v:
                            tot += f
                        else:
                            tot += f + 1
                elif sg < 0:
                    v = -t * sg + a0               # walls at v = m >= 1
                    f = v.numerator // v.denominator
                    if strict and f == v and f >= 1:
                        f -= 1
                    if f > 0:
                        tot += f
            return tot

        def on_wall(t):
            for a0, sg in rd:
                if sg != 0:
                    v = t * sg - a0
                    if v.denominator == 1:
                        return True
            return False

        def times_in(t1, t2, incl_hi=True):
            """sorted crossing times in (t1, t2] (or (t1, t2))."""
            out = []
            for a0, sg in rd:
                if sg > 0:
                    # m >= 0 with t = (m + a0)/sg
                    v1 = t1 * sg - a0
                    m = max(0, (v1.numerator // v1.denominator) + 1)
                    while True:
                        tm = (m + a0) / sg
                        if tm > t2 or (tm == t2 and not incl_hi):
                            break
                        if tm > t1:
                            out.append(tm)
                        m += 1
                elif sg < 0:
                    # m >= 1 with t = (m - a0)/(-sg)
                    v1 = -t1 * sg + a0
                    m = max(1, (v1.numerator // v1.denominator) + 1)
                    while True:
                        tm = (m - a0) / (-sg)
                        if tm > t2 or (tm == t2 and not incl_hi):
                            break
                        if tm > t1:
                            out.append(tm)
                        m += 1
            out.sort()
            return out

        blk = self.blk
        cache = {}

        def state(t):
            if t in cache:
                return cache[t]
            mu = [0] * r
            for j in C:
                mu[j] = -(1 + l * t) * g[j] + t * p0[j]
            u = self.locate(mu)
            P2, inc = blk.apply(u, p0, [0] * r)
            H2 = H0
            for j in C:
                if inc[j]:
                    H2 = ops.add(H2, ops.scale(h[j], inc[j]))
            bad = ops.sign(H2) <= 0 or tpos_of(A, h, ops, P2, H2) is not None
            res = (bad, P2, H2, inc)
            cache[t] = res
            if stats is not None:
                stats['evals'] = stats.get('evals', 0) + 1
            return res

        def generic(t, lo, hi):
            """a non-wall point near t inside (lo, hi)."""
            if not on_wall(t):
                return t
            for k in range(1, 200):
                for w in (Fr(1, 2 + k), Fr(k + 1, k + 2)):
                    tt = lo + (hi - lo) * w
                    if not on_wall(tt):
                        return tt
            raise AssertionError('no generic point')

        # first crossing
        firsts = []
        for a0, sg in rd:
            if sg > 0:
                firsts.append(a0 / sg)
            elif sg < 0:
                firsts.append((1 - a0) / (-sg))
        t1 = min(firsts)
        assert t_end is None or t1 < t_end
        t_lo = Fr(0)
        t_hi = None
        end_case = False
        tt = 2 * t1
        while True:
            if t_end is not None and tt >= t_end:
                st = state(t_end)
                if not st[0]:
                    if stats is not None:
                        stats['exhausted'] = stats.get('exhausted', 0) + 1
                    return self._commit(G, st, count(t_end, strict=True))
                t_hi = t_end
                end_case = True
                break
            tt = generic(tt, t_lo, tt * 2 if t_end is None else min(2 * tt, t_end))
            st = state(tt)
            if st[0]:
                t_hi = tt
                break
            t_lo = tt
            tt = 2 * tt
            if stats is not None:
                stats['dbl'] = stats.get('dbl', 0) + 1
        # bisection on t
        def cnt_hi():
            return count(t_hi, strict=True) if end_case and t_hi == t_end else count(t_hi)
        while cnt_hi() - count(t_lo) > enum:
            tm = generic((t_lo + t_hi) / 2, t_lo, t_hi)
            if state(tm)[0]:
                t_hi = tm
                end_case = False
            else:
                t_lo = tm
            if stats is not None:
                stats['bis'] = stats.get('bis', 0) + 1
        ts = times_in(t_lo, t_hi, incl_hi=not (end_case and t_hi == t_end))
        uniq = []
        for t in ts:
            if uniq and uniq[-1][0] == t:
                uniq[-1][1] += 1
            else:
                uniq.append([t, 1])
        for k, (t, mult) in enumerate(uniq):
            tn = uniq[k + 1][0] if k + 1 < len(uniq) else t_hi
            if k + 1 < len(uniq):
                tq = (t + tn) / 2
            else:
                tq = t_hi
            st = state(tq)
            if st[0]:
                if mult > 1:
                    raise Packet('packet of %d walls at the critical crossing' % mult)
                if stats is not None:
                    outside = any(st[1][s] > 0 and ops.sign(ops.sub(ops.scale(h[s], st[1][s]), st[2])) >= 0
                                  for s in range(r) if s not in self.C)
                    k2 = 'T_out' if outside else 'T_in'
                    stats[k2] = stats.get(k2, 0) + 1
                return self._commit(G, st, count(t))
        raise AssertionError('closed macro: no first T found in bracket')

    def _commit(self, G, st, nf):
        bad, P2, H2, inc = st
        G.p = list(P2)
        G.H = H2
        for j in self.C:
            G.c[j] -= inc[j]
        G.firings += nf
        return nf


# ---------------------------------------------------------------------------------------------- REDUCE
def reduce_game(A, p, h, H, ops=INT, macro='closed', rng=None, fire_cap=10 ** 6, trace=False, check=True,
                max_g_retries=20):
    """Run REDUCE. Returns (Game, stats)."""
    r = len(A)
    G = Game(A, p, h, H, ops)
    rng = rng or random.Random(12345)
    st = dict(steps=0, phases=0, resets=0, single=0, fin=0, aff=0, aff_empty=0, aff_fir=0, sel=0, maxsel=0,
              maxfin=0, packets=0, ties=0, evals=0, end=None, both_ok=0, finrun_viol=0)
    tr = [] if trace else None
    psd_cache = {}
    blk_cache = {}
    npos_cache = {}

    def psd_info(P):
        key = tuple(sorted(P))
        if key not in psd_cache:
            psd_cache[key] = inertia([[A[i][j] for j in key] for i in key])
        return psd_cache[key]

    def component(i, P):
        seen = {i}
        stck = [i]
        while stck:
            a = stck.pop()
            for b in P:
                if b not in seen and A[a][b] != 0:
                    seen.add(b)
                    stck.append(b)
        return sorted(seen)

    while True:                                           # phase
        st['phases'] += 1
        P = set()
        nsel = 0
        while True:
            k = G.tpos()
            if k:
                st['end'] = k
                st['maxsel'] = max(st['maxsel'], nsel)
                return G, st, tr
            i = next(j for j in range(r) if G.p[j] > 0)
            d = G.fire(i)
            st['steps'] += 1
            st['single'] += 1
            st['sel'] += 1
            nsel += 1
            if tr is not None:
                tr.append(('sel', i, d))
            P.add(i)
            pl, mi, ze = psd_info(P)
            if mi > 0:
                st['resets'] += 1
                st['maxsel'] = max(st['maxsel'], nsel)
                if tr is not None:
                    tr.append(('reset', tuple(sorted(P))))
                break
            C = component(i, P)
            if psd_info(C)[2] == 0:                       # finite type
                nf = 0
                while True:
                    pos = [j for j in C if G.p[j] > 0]
                    if not pos:
                        break
                    k = G.tpos()
                    if k:
                        st['end'] = k
                        st['maxsel'] = max(st['maxsel'], nsel)
                        return G, st, tr
                    d = G.fire(pos[0])
                    nf += 1
                    st['steps'] += 1
                    st['fin'] += 1
                    if tr is not None:
                        tr.append(('fin', pos[0], d))
                if nf:
                    key = tuple(C)
                    if key not in npos_cache:
                        npos_cache[key] = finite_pos_roots(A, C)
                    if nf > npos_cache[key]:
                        st['finrun_viol'] += 1
                    st['maxfin'] = max(st['maxfin'], nf)
            else:                                         # affine type
                key = tuple(C)
                if key not in blk_cache:
                    blk_cache[key] = AffMacro(A, C)
                am = blk_cache[key]
                snap = G.snapshot()
                for attempt in range(max_g_retries):
                    g = am.draw_g(rng)
                    try:
                        if macro == 'closed':
                            nf = am.closed(G, g, stats=st)
                        elif macro == 'naive-slp':
                            nf = am.naive(G, g, 'slp', fire_cap)
                        elif macro == 'naive-least':
                            nf = am.naive(G, g, 'least', fire_cap)
                        elif macro == 'both':
                            nf = am.closed(G, g, stats=st)
                            res_c = G.snapshot()
                            G.restore(snap)
                            nf2 = am.naive(G, g, 'slp', fire_cap)
                            res_n = G.snapshot()
                            if not (res_c[0] == res_n[0] and ops.sign(ops.sub(res_c[1], res_n[1])) == 0
                                    and res_c[2] == res_n[2] and nf == nf2):
                                raise AssertionError('closed != naive-slp: %r' % ((C, nf, nf2, res_c[0], res_n[0]),))
                            st['both_ok'] += 1
                        else:
                            raise ValueError(macro)
                        break
                    except Packet:
                        st['packets'] += 1
                        G.restore(snap)
                    except Tie:
                        st['ties'] += 1
                        G.restore(snap)
                else:
                    raise AssertionError('no generic g found')
                st['steps'] += 1
                st['aff'] += 1
                st['aff_fir'] += nf
                if nf == 0:
                    st['aff_empty'] += 1
                if tr is not None:
                    tr.append(('aff', tuple(C), nf))
                if check:
                    assert not any(G.p[j] > 0 for j in C) or G.tpos(), 'affine macro ended early'
                k = G.tpos()
                if k:
                    st['end'] = k
                    st['maxsel'] = max(st['maxsel'], nsel)
                    return G, st, tr


def verify(A, p0, h, H0, G, ops=INT):
    """exact consistency of the endpoint with the displacement c, and T-position at the end."""
    r = len(A)
    for k in range(r):
        if G.p[k] != p0[k] - sum(G.c[s] * A[s][k] for s in range(r)):
            return 'positions'
    Hc = H0
    for s in range(r):
        if G.c[s]:
            Hc = ops.sub(Hc, ops.scale(h[s], G.c[s]))
    if ops.sign(ops.sub(Hc, G.H)) != 0:
        return 'height'
    if ops.sign(G.H) <= 0:
        return 'nonpositive height'
    if any(x < 0 for x in G.c):
        return 'negative displacement'
    if G.tpos() is None:
        return 'not T'
    return None


# ---------------------------------------------------------------------------------------------- bound
def c_bound(r):
    import math
    M = math.factorial(10) * 3 ** 10
    return (r + 1) * (r * r + 122) * (1 + math.ceil(10 * M * (1 + math.log(M))) * (r + 1) ** 10)
