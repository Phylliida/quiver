"""Input-specific descent caps from the candidate acyclic quivers' own axis geometry (part (b)).

For an acyclic Q (any labelling) we compute, in Q's coordinates (topological labelling):
  rho, y^+- (positive eigenvectors of Phi_Q), p = -chi_Q(y^-, .), q = -chi_Q(y^+, .), u = p/q,
  the n wall residues log u(P_i) mod l (l = 2 log rho), the axis chambers of one period (descent in Q's own
  coordinates at phi_u = u q - p, which is a seed order with transport id, so Prop. descent applies), and
  g_delta(Q) = inf over delta-good u of min_{pi simple} phi_u(pi)/sqrt(u).
For an order sigma of B: kappa(Q,sigma) = chi_U(z_+, z_-)/chi_Q(y^-, y^+), z_+- = U^{-T} lam_+-^T (writeup Lemma scale).
Cap (descent sibling's Thm H' + Lemma scale): at a seed order of the pattern of Q and delta-good u(theta),
  steps <= sum_k |theta lam_+(e_k) + lam_-(e_k)| / (sqrt(theta) sqrt|kappa| g_delta(Q)) - n.
Float (mpmath) implementation; every quantity is an explicit algebraic number, so an exact version is routine.
"""
import sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation'); sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/descent/code')
import mutation_acyclic as M
import mpmath as mp
import dlib

def pval(p, x):
    v = mp.mpf(0)
    for c in reversed(p): v = v * x + c
    return v

def topo_relabel(Q):
    n = len(Q); order = dlib.topo([[max(Q[i][j], 0) for j in range(n)] for i in range(n)])
    # dlib.topo(X): order with X[u][v] == 0 for later u ... we need arrows i->j (Q[i][j] > 0) from earlier to later
    rem = set(range(n)); order = []
    while rem:
        src = [v for v in sorted(rem) if all(Q[w][v] <= 0 for w in rem)]
        order.append(src[0]); rem.discard(src[0])
    return [[Q[order[a]][order[b]] for b in range(n)] for a in range(n)]

class QAxis:
    def __init__(self, Q, delta_frac=None):
        Q = topo_relabel(Q); self.Q = Q; n = len(Q); self.n = n
        od = M.ExactOrder(Q, list(range(n))); assert od.type == 'wild', od.type
        R = od.R; R.refine_to(mp.mp.prec + 30)
        rho = (mp.mpf(R.L) + mp.mpf(R.H)) / 2 / mp.mpf(2) ** R.k; self.rho = rho; self.ell = 2 * mp.log(rho)
        U = od.U; self.U = U
        yp = [pval(p, rho) for p in od.yp]; ym = [pval(p, rho) for p in od.ym]
        if sum(yp) < 0: yp = [-x for x in yp]
        if sum(ym) < 0: ym = [-x for x in ym]
        assert min(yp) > 0 and min(ym) > 0
        self.yp, self.ym = yp, ym
        self.chi = lambda x, y: mp.fsum(x[a] * U[a][b] * y[b] for a in range(n) for b in range(n) if U[a][b])
        self.p = lambda x: -self.chi(ym, x); self.q = lambda x: -self.chi(yp, x)
        Ui = M.inv_unitri(U)  # [P_i] = U^{-T} e_i  (chi([P_i], x) = x_i)
        P = [[Ui[j][i] for j in range(n)] for i in range(n)]   # row i = column i of U^{-1}... check below
        # chi(P_i, e_k) must be delta_ik: P_i^T U e_k = sum_a P_i[a] U[a][k]
        Pv = []
        for i in range(n):
            v = [Ui[a][i] for a in range(n)]   # candidate
            if all(sum(v[a] * U[a][k] for a in range(n)) == int(i == k) for k in range(n)): Pv.append(v); continue
            v = [Ui[i][a] for a in range(n)]
            assert all(sum(v[a] * U[a][k] for a in range(n)) == int(i == k) for k in range(n))
            Pv.append(v)
        self.Pclass = Pv
        self.logu_P = [mp.log(self.p(v) / self.q(v)) for v in Pv]
        for v in Pv: assert self.p(v) > 0 and self.q(v) > 0
        self.delta = self.ell / (4 * (2 * n + 1)) if delta_frac is None else self.ell * delta_frac
        self._chambers()

    def _chambers(self):
        n = self.n; ell = self.ell; base = min(self.logu_P)
        res = sorted(base + mp.fmod(w - base, ell) for w in self.logu_P)
        walls = res + [res[0] + ell]
        self.walls = walls; self.cham = []
        for j in range(n):
            a, b = walls[j], walls[j + 1]
            if b - a < mp.mpf(10) ** (-30): continue
            um = mp.e ** ((a + b) / 2)
            Phi = [um * self.q(self._e(k)) - self.p(self._e(k)) for k in range(n)]
            st, G, H = dlib.descent_f(self.U, Phi, N_cap=10 ** 5)
            assert st['kind'] == 'obtuse', st['kind']
            assert M.acyclic_from_gamma(self.U, G) is not None
            pis = [(self.p(g), self.q(g)) for g in G]
            self.cham.append((a, b, G, pis))

    def _e(self, k): return [int(i == k) for i in range(self.n)]

    def g_delta(self, delta=None):
        d = self.delta if delta is None else delta; best = None
        for a, b, G, pis in self.cham:
            lo, hi = a + d, b - d
            if lo > hi: continue
            for p, q in pis:
                f = lambda lu: (mp.e ** lu * q - p) / mp.e ** (lu / 2)
                cands = [f(lo), f(hi)]
                if p < 0 < q:
                    lu = mp.log(-p / q)
                    if lo < lu < hi: cands.append(f(lu))
                v = min(cands)
                assert v > 0
                if best is None or v < best: best = v
        return best

def kappa(od_lp, od_lm, U, rho, QA):
    """chi_U(z_+, z_-) / chi_Q(y^-, y^+) with lam_+- evaluated at rho."""
    n = len(U); lp = [pval(p, rho) for p in od_lp]; lm = [pval(p, rho) for p in od_lm]
    Ui = M.inv_unitri(U)   # z = U^{-T} lam^T : z_a = sum_b Ui[b][a] lam_b
    zp = [mp.fsum(Ui[b][a] * lp[b] for b in range(n)) for a in range(n)]
    zm = [mp.fsum(Ui[b][a] * lm[b] for b in range(n)) for a in range(n)]
    num = mp.fsum(zp[a] * U[a][b] * zm[b] for a in range(n) for b in range(n) if U[a][b])
    den = QA.chi(QA.ym, QA.yp)
    return num / den, lp, lm

def cap_for(od, QA, theta, delta=None):
    """descent cap at an order od (ExactOrder of B) for candidate axis data QA and theta = s^2."""
    R = od.R; R.refine_to(mp.mp.prec + 30)
    rho = (mp.mpf(R.L) + mp.mpf(R.H)) / 2 / mp.mpf(2) ** R.k
    k, lp, lm = kappa(od.lp, od.lm, od.U, rho, QA)
    th = mp.mpf(theta.numerator) / theta.denominator if hasattr(theta, 'numerator') else mp.mpf(theta)
    H = mp.fsum(abs(th * a + b) for a, b in zip(lp, lm))
    g = QA.g_delta(delta)
    return H / (mp.sqrt(th) * mp.sqrt(abs(k)) * g) - od.n, dict(kappa=k, g=g, H=H)
