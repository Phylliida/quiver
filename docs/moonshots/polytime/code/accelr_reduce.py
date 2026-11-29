"""Exact ACCEL-R (writeup Theorem accelr; STOPPING-CONDITION.md A.3) with the round-9 REDUCE (A.4) as the top
reduction.  Subclass of thmg/code/xaccelr.XAccelR: thick steps (best thick macro-move, Euclidean division for
alpha = 2) are unchanged; the episode's top reduction is reduce.reduce_game on the Gram matrix of S with heights in
Z[rho] (exact signs by the solver's Rho interval refinement + exact zero test), closed-form affine macro.
Extra checks: NoProgress (Gamma unchanged by an episode = sub-call + REDUCE; must never happen at a generic s),
exact consistency of every REDUCE endpoint (positions = pairings of the new row, height = phi(new row)),
T-position at the end of every REDUCE.  Statistics per episode: REDUCE steps, phases, resets, singles, finite
firings, affine macros, affine firings, X_ep = log2(h(y)/min h(S)), Gram inertia."""
import sys, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/polytime/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/thmg/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/accel/code')
import xaccelr as XA
from xalgn import psub, pscale, padd
from reduce import reduce_game, inertia, verify


class NoProgress(Exception):
    pass


class RhoOps:
    kind = 'rho'

    def __init__(self, st):
        self.st = st

    def sign(self, x): return self.st.sgn(x)

    @staticmethod
    def add(a, b): return padd(a, b)

    @staticmethod
    def sub(a, b): return psub(a, b)

    @staticmethod
    def scale(a, k): return pscale(a, k)


class XAccelRReduce(XA.XAccelR):
    def __init__(self, od, s, macro='closed', **kw):
        super().__init__(od, s, **kw)
        self.ops = RhoOps(self.st)
        self.macro = macro
        self.nred = 0
        self.noprog = 0
        self.red_steps = 0
        self.maxbits = self._bits()

    def _bits(self):
        return max(abs(x).bit_length() for row in self.st.G for x in row)

    def do_thick(self, bt):
        super().do_thick(bt)
        self.maxbits = max(self.maxbits, self._bits())

    def rec(self, I, lev):
        st = self.st
        last = None
        prev = None
        run_ep = 0
        while True:
            if not self.has_pos(I):
                return
            bt = self.best_thick(I)
            if bt is not None:
                self.T[lev] += 1
                self.do_thick(bt)
                last = 'thick'
                run_ep = 0
                if prev is not None:
                    prev['next'] = 'thick'
                continue
            if last == 'episode':
                self.D[lev] += 1
                prev['next'] = 'episode'
                ok = self.sgn(psub(prev['h_start'], pscale(prev['h_end'], 2))) > 0
                self.dprime.append((lev, ok, prev['ratio'], prev['finer']))
            y = self.top(I)
            S = [i for i in I if i != y]
            h_start = st.H[y]
            before = [row[:] for row in st.G]
            self.rec(S, lev + 1)
            ep = self.top_reduce(y, S)
            if st.G == before:
                self.noprog += 1
                raise NoProgress('episode changed nothing (level %d)' % lev)
            ep.update(level=lev, h_start=h_start, h_end=st.H[y], next='end')
            ep['ratio'] = round(2.0 ** max(-1000.0, st.log2(st.H[y]) - st.log2(h_start)), 6)
            ep['finer'] = any(st.Gs[y][sg] > 0 and self.lt(pscale(st.H[y], 2 * st.Gs[y][sg]), st.H[sg]) for sg in S)
            self.E[lev] += 1
            run_ep += 1
            self.maxrun = max(self.maxrun, run_ep)
            self.episodes.append(ep)
            last = 'episode'
            prev = ep

    def top_reduce(self, y, S):
        st = self.st
        r = len(S)
        n = self.n
        A = [[st.Gs[S[a]][S[b]] for b in range(r)] for a in range(r)]
        h = [st.H[S[a]] for a in range(r)]
        p = [st.Gs[y][S[a]] for a in range(r)]
        Hy = st.H[y]
        hmin = h[0]
        for a in range(1, r):
            if self.lt(h[a], hmin):
                hmin = h[a]
        X = st.log2(Hy) - st.log2(hmin)
        self.nred += 1
        G, rs, _ = reduce_game(A, p, h, Hy, ops=self.ops, macro=self.macro, rng=random.Random(self.nred),
                               fire_cap=self.fire_cap)
        v = verify(A, p, h, Hy, G, ops=self.ops)
        assert v is None, 'REDUCE endpoint: ' + v
        yv = [st.G[y][t] - sum(G.c[a] * st.G[S[a]][t] for a in range(r)) for t in range(n)]
        assert self.sgn(psub(G.H, st.h(yv))) == 0, 'height mismatch'
        st.set_row(y, yv, G.H)
        assert [st.Gs[y][S[a]] for a in range(r)] == G.p, 'positions mismatch'
        self.macros += rs['steps']
        self.red_steps += rs['steps']
        self.maxbits = max(self.maxbits, self._bits())
        if self.macros > self.macro_cap:
            raise XA.Cap('macro')
        self.equiv += G.firings if G.firings < 10 ** 15 else 0
        ine = inertia(A) if r else (0, 0, 0)
        ep = dict(r=r, typ=self.gram_type(A), X=round(X, 3), M1=rs['single'] + rs['fin'], M2=0, M3=rs['aff'], M4=0,
                  fir=G.firings, a2walls=0, ties=rs['ties'], tl=None, kind=rs['end'],
                  steps=rs['steps'], phases=rs['phases'], resets=rs['resets'], aff=rs['aff'],
                  aff_fir=rs['aff_fir'], inert=ine, packets=rs['packets'])
        return ep
