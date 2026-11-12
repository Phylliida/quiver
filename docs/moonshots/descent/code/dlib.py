"""Instrumented descent experiments (descent-length moonshot).

Mirrors mutation_acyclic.descent (exact) in mpmath floats, with instrumentation, and provides generators of
YES instances with known seed orders (c-vectors tracked through principal-coefficient mutation)."""
import sys, random, itertools, math
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
from fractions import Fraction
import mpmath as mp
mp.mp.dps = 60

# ---------------------------------------------------------------- instances
def rand_acyclic(n, W, rng, p=0.8):
    while True:
        B = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < p:
                    w = rng.randint(1, W); B[i][j] = w; B[j][i] = -w
        if M.is_connected(B): return B

def random_seed(B0, L, rng):
    """L random mutations (no immediate repeats) from the acyclic seed (B0, I). -> B, C (c-vectors = columns), path"""
    n = len(B0); B = [r[:] for r in B0]; C = M.identity(n); path = []; prev = None
    for _ in range(L):
        k = rng.choice([v for v in range(n) if v != prev]); prev = k
        B, C = M.extended_mutate(B, C, k); path.append(k)
    return B, C, path

def run_path(B0, path):
    n = len(B0); B = [r[:] for r in B0]; C = M.identity(n)
    for k in path: B, C = M.extended_mutate(B, C, k)
    return B, C

def topo(X):
    n = len(X); rem = set(range(n)); out = []
    while rem:
        c = [v for v in sorted(rem) if all(X[u][v] == 0 for u in rem if u != v)]
        if not c: return None
        out.append(c[0]); rem.discard(c[0])
    return out

def seed_order(B0, B, C):
    """seed order sigma of B^t = B (Prop seedorder) from the c-vectors; checks U(B, sigma) = Gram."""
    n = len(B0); U0 = M.companion(B0, list(range(n)))
    cols = [[C[i][v] for i in range(n)] for v in range(n)]
    X = [[sum(cols[v][i] * U0[i][j] * cols[w][j] for i in range(n) for j in range(n)) for w in range(n)] for v in range(n)]
    sig = topo(X)
    assert sig is not None
    U = M.companion(B, sig)
    assert all(U[a][b] == X[sig[a]][sig[b]] for a in range(n) for b in range(n)), 'seed order mismatch'
    return sig

def mutation_distance_upper(B, limit=200000):
    """BFS distance (unlabelled up to relabelling, n<=6) from B to an acyclic quiver; None if limit hit."""
    from collections import deque
    key = M.canonical
    if M.is_acyclic(B): return 0
    seen = {key(B)}; dq = deque([(B, 0)])
    while dq:
        X, d = dq.popleft()
        for k in range(len(B)):
            Y = M.mutate(X, k)
            if M.is_acyclic(Y): return d + 1
            ky = key(Y)
            if ky not in seen:
                seen.add(ky)
                if len(seen) > limit: return None
                dq.append((Y, d + 1))
    return None

# ---------------------------------------------------------------- spectral data (exact normalisation of the solver)
def pval(p, x):
    v = mp.mpf(0)
    for c in reversed(p): v = v * x + c
    return v

class Spec:
    def __init__(self, B, order, grid=True):
        self.od = od = M.ExactOrder(B, order); self.n = len(B); self.U = od.U; self.type = od.type
        if od.type != 'wild': return
        od.R.refine_to(mp.mp.prec + 20)
        self.rho = (mp.mpf(od.R.L) + mp.mpf(od.R.H)) / 2 / mp.mpf(2) ** od.R.k
        self.lp = [pval(p, self.rho) for p in od.lp]; self.lm = [pval(p, self.rho) for p in od.lm]
        self.grid = od.grid() if grid else None
    def phi(self, s):
        s = mp.mpf(s.numerator) / s.denominator if isinstance(s, Fraction) else mp.mpf(s)
        return [s * a + b / s for a, b in zip(self.lp, self.lm)]
    def theta(self):
        """theta_a = |lam_-(e_a)/lam_+(e_a)|: the c-vector wall of e_a is crossed at s^2 = theta_a."""
        return [abs(b / a) for a, b in zip(self.lp, self.lm)]

# ---------------------------------------------------------------- instrumented descent (mirrors M.descent)
def descent_f(U, Phi, N_cap=10 ** 6, E_cap=10 ** 60, trace=False):
    n = len(U); S = M.sym(U)
    G = M.identity(n); Hs = list(Phi); sg = [1] * n
    for i in range(n):
        if Hs[i] < 0: G[i] = [-x for x in G[i]]; Hs[i] = -Hs[i]; sg[i] = -1
    Gs = [[sg[i] * sg[j] * S[i][j] for j in range(n)] for i in range(n)]
    st = dict(steps=0, case1=0, case2=0, alphas={}, maxent=1, H0sum=float(sum(Hs)), H0max=float(max(Hs)))
    tr = []
    while st['steps'] < N_cap:
        best = None
        for i in range(n):
            for j in range(n):
                al = Gs[i][j]
                if i != j and al > 0 and 2 * Hs[i] - al * Hs[j] > 0:
                    x = al * Hs[j]; y = 2 * Hs[i] - x; d = x if y >= x else y
                    if best is None or d > best[3]: best = (i, j, al, d)
        if best is None:
            acute = any(Gs[i][j] > 0 for i in range(n) for j in range(i + 1, n))
            st['kind'] = 'stuck' if acute else 'obtuse'; break
        i, j, al, _ = best
        v = [G[i][k] - al * G[j][k] for k in range(n)]; hv = Hs[i] - al * Hs[j]; e = 1
        if hv < 0: v = [-x for x in v]; hv = -hv; e = -1; st['case2'] += 1
        else: st['case1'] += 1
        st['alphas'][al] = st['alphas'].get(al, 0) + 1
        if trace: tr.append((i, j, al, e, float(Hs[i]), float(hv)))
        G[i] = v; Hs[i] = hv
        for k in range(n):
            if k != i: Gs[i][k] = e * (Gs[i][k] - al * Gs[j][k]); Gs[k][i] = Gs[i][k]
        st['steps'] += 1
        me = max(abs(x) for x in v)
        if me > st['maxent']: st['maxent'] = me
        if me > E_cap: st['kind'] = 'cap'; break
    else:
        st['kind'] = 'cap'
    st['hmin'] = float(min(Hs)); st['Hsum'] = float(sum(Hs))
    if trace: st['trace'] = tr
    return st, G, Hs

# ---------------------------------------------------------------- analysis of the end basis
def analyse_end(U, G):
    """Gram triangular? C0 = Gamma-coordinates of e_a (rows of G^-1); sign-coherent? StOk? total height."""
    n = len(U); out = {}
    aq = M.acyclic_from_gamma(U, G); out['tri'] = aq is not None
    Gi = M.int_inverse(G); out['C0'] = Gi
    eps = []
    for r in Gi:
        if all(x >= 0 for x in r) and any(r): eps.append(1)
        elif all(x <= 0 for x in r) and any(r): eps.append(-1)
        else: eps = None; break
    out['coherent'] = eps is not None
    out['cert0'] = bool(eps) and (M.st_ok(U, eps) or M.st_ok(U, [-x for x in eps]))
    out['ht0'] = sum(abs(x) for r in Gi for x in r)
    out['maxC0'] = max(abs(x) for r in Gi for x in r)
    out['maxG'] = max(abs(x) for r in G for x in r)
    if aq: out['Qgamma'] = M.upper(aq[0])
    return out

def certify_small(od, G, mwin=4):
    Gi = M.int_inverse(G)
    for m in [0, 1, -1, 2, -2, 3, -3, 4, -4][:2 * mwin + 1]:
        C = M.mat_mul(M.transpose(od.power(m)), Gi); eps = []
        for r in C:
            if all(x >= 0 for x in r) and any(r): eps.append(1)
            elif all(x <= 0 for x in r) and any(r): eps.append(-1)
            else: eps = None; break
        if eps is None: continue
        if M.st_ok(od.U, eps) or M.st_ok(od.U, [-x for x in eps]): return m
    return None

def set_precision(B, C=None):
    n = len(B); beta = max(abs(x) for r in B for x in r)
    mc = max(abs(x) for r in C for x in r) if C else 1
    mp.mp.dps = 40 + n * len(str(beta)) + 2 * len(str(mc))
    return mp.mp.dps

def ht_profile(U, Phi, N_cap=10 ** 6):
    """replay the descent, recording Sum_i ht_Pi(gamma_i) (heights in the FINAL basis) after each step, and per-step
    data. Returns (st, profile, negs) where negs counts basis vectors with a negative coordinate in the final basis."""
    st, Gf, H = descent_f(U, Phi, N_cap=N_cap, trace=True)
    Gi = M.int_inverse(Gf)
    n = len(U)
    def coords(v): return [sum(v[a] * Gi[a][i] for a in range(n)) for i in range(n)]
    # replay
    S = M.sym(U); G = M.identity(n); sg = [1 if x >= 0 else -1 for x in Phi]
    for i in range(n):
        if sg[i] < 0: G[i] = [-x for x in G[i]]
    prof = []; negs = 0
    def tot():
        nonlocal negs
        s = 0
        for g in G:
            c = coords(g)
            if min(c) < 0: negs += 1
            s += sum(c)
        return s
    prof.append(tot())
    for (i, j, al, e, hi, hv) in st['trace']:
        v = [e * (G[i][k] - al * G[j][k]) for k in range(n)]; G[i] = v; prof.append(tot())
    assert G == Gf
    return st, prof, negs

def depth(x, S):
    """Brink-Howlett depth (with dp(simple) = 1) of a positive root x given in simple-root coordinates, S = symmetrised
    Gram matrix of the simple system: reduce by any simple reflection with positive pairing."""
    n = len(x); x = list(x); d = 1
    while sum(x) > 1:
        for k in range(n):
            p = sum(S[k][j] * x[j] for j in range(n))
            if p > 0:
                x[k] -= p; d += 1; break
        else:
            raise ValueError('not a positive real root')
        if min(x) < 0: raise ValueError('negative coordinate')
    return d

def dp_profile(U, Phi, N_cap=10 ** 6):
    """replay the descent: Sum_i ht and Sum_i depth of gamma_i in the FINAL basis after each step."""
    st, Gf, H = descent_f(U, Phi, N_cap=N_cap, trace=True)
    n = len(U); Gi = M.int_inverse(Gf)
    Sf = M.mat_mul(M.mat_mul(Gf, M.sym(U)), M.transpose(Gf))  # symmetrised Gram of the final basis
    def coords(v): return [sum(v[a] * Gi[a][i] for a in range(n)) for i in range(n)]
    G = M.identity(n); sg = [1 if x >= 0 else -1 for x in Phi]
    for i in range(n):
        if sg[i] < 0: G[i] = [-x for x in G[i]]
    def tot():
        cs = [coords(g) for g in G]
        return sum(sum(c) for c in cs), sum(depth(c, Sf) for c in cs), [depth(c, Sf) for c in cs]
    prof = [tot()]
    for (i, j, al, e, hi, hv) in st['trace']:
        G[i] = [e * (G[i][k] - al * G[j][k]) for k in range(n)]; prof.append(tot())
    return st, prof
