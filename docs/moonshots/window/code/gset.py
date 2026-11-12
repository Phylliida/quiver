"""The good set G(sigma) of an order: theta = s^2 rho^{2m} certifies iff StOk(U, +-eps(theta)),
eps(theta)_k = sgn(theta lam_+(e_k) + lam_-(e_k)).  Exact (Q(rho)) and float (mpmath) versions.

Exact objects use mutation_acyclic.ExactOrder (lam_+- = od.lp, od.lm, polynomials in rho, solver normalisation;
the solver's descent uses heights a^2 lam_+ + b^2 lam_- for s = a/b, i.e. theta = s^2).
"""
import sys, itertools
from fractions import Fraction
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
import mpmath as mp

def shift(p, k):
    """p(rho) * rho^k for k >= 0 (polynomial)."""
    return ([0] * k + list(p)) if p else []

# ------------------------------------------------------------------------------------------------ exact
class ExactG:
    """exact good-set data of a wild order.
    bps: list of breakpoint groups [(k1,k2,...)] sorted increasingly (ties grouped exactly);
    pats: sign pattern on each of the len(bps)+1 open intervals; good: list of bools."""
    def __init__(self, od):
        assert od.type == 'wild'
        self.od = od; R = od.R; n = od.n; U = od.U
        sp = [R.sign(p) for p in od.lp]; sm = [R.sign(p) for p in od.lm]
        self.degenerate = any(x == 0 for x in sp + sm)
        if self.degenerate: return
        self.sp, self.sm = sp, sm
        ks = [k for k in range(n) if sp[k] != sm[k]]
        # theta_i < theta_j <=> sign((lm_j lp_i - lm_i lp_j) * sp_i * sp_j) < 0
        def cmp(i, j):
            return R.sign(M.psub(M.pmul(od.lm[j], od.lp[i]), M.pmul(od.lm[i], od.lp[j]))) * sp[i] * sp[j]
        import functools
        ks.sort(key=functools.cmp_to_key(cmp))
        groups = []
        for k in ks:
            if groups and cmp(groups[-1][0], k) == 0: groups[-1].append(k)
            else: groups.append([k])
        self.bps = [tuple(g) for g in groups]
        pat = list(sm); self.pats = [tuple(pat)]
        for g in groups:
            for k in g: pat[k] = sp[k]
            self.pats.append(tuple(pat))
        self.good = [M.st_ok(U, list(p)) or M.st_ok(U, [-x for x in p]) for p in self.pats]

    def nonempty(self):
        return (not self.degenerate) and any(self.good)

    def locate(self, s2, m):
        """index j of the interval containing theta = s2 * rho^(2m) (s2 rational > 0); None if theta is a breakpoint."""
        od = self.od; R = od.R; a, b = s2.numerator, s2.denominator
        def side(k):  # sign(theta - theta_k)
            if m >= 0: v = M.padd(M.pscale(shift(od.lp[k], 2 * m), a), M.pscale(od.lm[k], b))
            else: v = M.padd(M.pscale(od.lp[k], a), M.pscale(shift(od.lm[k], -2 * m), b))
            return R.sign(v) * self.sp[k]
        j = 0
        for g in self.bps:
            sd = side(g[0])
            if sd == 0: return None
            if sd > 0: j += 1
            else: break
        return j

    def certifies(self, s2, m):
        j = self.locate(s2, m)
        return None if j is None else self.good[j]

# ------------------------------------------------------------------------------------------------ float
def pval(p, x):
    v = mp.mpf(0)
    for c in reversed(p): v = v * x + c
    return v

class FloatG:
    """float version in log coordinates: x = log(theta) / log(rho^2) (so m-shifts are integer translations)."""
    def __init__(self, od, prec_bits=None):
        R = od.R; R.refine_to((prec_bits or mp.mp.prec) + 20)
        self.od = od; n = od.n
        self.rho = (mp.mpf(R.L) + mp.mpf(R.H)) / 2 / mp.mpf(2) ** R.k
        self.L = 2 * mp.log(self.rho)
        self.lp = [pval(p, self.rho) for p in od.lp]; self.lm = [pval(p, self.rho) for p in od.lm]
        ex = ExactG(od); self.ex = ex
        self.degenerate = ex.degenerate
        if ex.degenerate: return
        self.bpx = [mp.log(-self.lm[g[0]] / self.lp[g[0]]) / self.L for g in ex.bps]   # sorted
        self.good = ex.good; self.pats = ex.pats
        # good intervals in x-coordinates (lo, hi), with -inf/+inf for tails
        iv = []; edges = [-mp.inf] + self.bpx + [mp.inf]
        for j, g in enumerate(self.good):
            if g: iv.append((edges[j], edges[j + 1]))
        self.intervals = iv

    def xs(self, s2):
        return mp.log(mp.mpf(s2.numerator) / s2.denominator) / self.L

    def cert_ms(self, s2, M_lo=-50, M_hi=50):
        """all m in [M_lo, M_hi] with x(s2) + m in a good interval."""
        x = self.xs(s2); out = []
        for lo, hi in self.intervals:
            a = mp.ceil(lo - x) if lo != -mp.inf else M_lo
            b = mp.floor(hi - x) if hi != mp.inf else M_hi
            a = max(int(a), M_lo); b = min(int(b), M_hi)
            out.extend(range(a, b + 1))
        return sorted(set(out))

    def min_abs_m(self, s2):
        """smallest |m| with x(s2)+m in G (exact tails handled analytically), None if G empty."""
        x = self.xs(s2); best = None
        for lo, hi in self.intervals:
            # integers m with lo < x+m < hi
            a = -mp.inf if lo == -mp.inf else lo - x
            b = mp.inf if hi == mp.inf else hi - x
            if a < 0 < b: return 0
            cand = int(mp.floor(a)) + 1 if a >= 0 else int(mp.ceil(b)) - 1
            if a < cand < b:
                if best is None or abs(cand) < abs(best): best = cand
        return best

    def lengths(self):
        """lengths (in periods) of the good intervals; inf for tails."""
        return [hi - lo for lo, hi in self.intervals]

def exact_Cm_certifies(od, G, m):
    """the solver's own test at (Gamma, m): sign-coherent rows + StOk up to global sign."""
    Gi = M.int_inverse(G)
    C = M.mat_mul(M.transpose(od.power(m)), Gi); eps = []
    for r in C:
        if all(x >= 0 for x in r) and any(r): eps.append(1)
        elif all(x <= 0 for x in r) and any(r): eps.append(-1)
        else: return None   # not sign-coherent (should never happen for triangular obtuse Gamma)
    return M.st_ok(od.U, eps) or M.st_ok(od.U, [-x for x in eps])
