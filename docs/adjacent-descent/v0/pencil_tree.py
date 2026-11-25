"""1-D pencil tree search for the user's first-found adjacent descent (V0-PROOF.md, moonshot R).

Every test of descend_adjacent at the beacon psi_x = sqrt(x)*l+ + l-/sqrt(x)  (x = sigma^2) is the sign of
x*l+(w) + l-(w) for an integer vector w:
  admissible  <=>  h(2m - al p) > 0         (given h(p) > 0, al > 0)
  flip        <=>  h(m - al p) < 0
  start sign  <=>  h(e_i) < 0
so a run is a function of where x sits among thresholds t_w = -l-(w)/l+(w).  We follow every branch:
a node is (frame C, open x-interval); a test whose threshold falls inside the interval splits the node.

usage: python3 pencil_tree.py NAME|random:SEED lo_factor hi_factor max_nodes [dps]
  interval (s^2*lo_factor, s^2*hi_factor), s^2 = 2^(1/(n+1)).
Output: live intervals per depth, halting statistics, and the deepest live intervals.
"""
import sys, itertools, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent'); sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
from mpmath import mp, mpf, eig, matrix as mpm
import user_v2_sim as S

def lambdas(U):
    """Sage-normalized l+, l- (sign rule applied) at the current precision, plus rho."""
    n = len(U); c = [[-x for x in row] for row in S.mat_mul(S.inv_unitri(U), S.T(U))]
    E, ER = eig(mpm([[c[j][i] for j in range(n)] for i in range(n)]))
    idx = sorted(range(n), key=lambda k: abs(E[k])); kp, km = idx[-1], idx[0]
    def norm(k):
        v = [ER[r, k].real for r in range(n)]; mx = max(abs(x) for x in v)
        f = next(x for x in v if abs(x) > mpf(10) ** (-mp.dps // 2) * mx)
        return [x / f for x in v]
    vp, vm = norm(kp), norm(km)
    w = [vp[k] + vm[k] for k in range(n)]
    UiT = S.T(S.inv_unitri(U)); x = [sum(UiT[i][j] * w[j] for j in range(n)) for i in range(n)]
    if sum(w[i] * x[i] for i in range(n)) < 0: vm = [-t for t in vm]
    return vp, vm, E[kp].real

def gram(C, U):
    n = len(C)
    return [[sum(C[a][i] * U[i][j] * C[b][j] for i in range(n) for j in range(n)) for b in range(n)] for a in range(n)]

class Pencil:
    def __init__(self, U):
        self.U = U; self.n = len(U); self.lp, self.lm, self.rho = lambdas(U)
    def ab(self, w):
        return (sum(w[k] * self.lp[k] for k in range(self.n)), sum(w[k] * self.lm[k] for k in range(self.n)))
    def sign(self, w, lo, hi):
        """sign of x*a+b on (lo,hi): +1/-1, or ('split', t)."""
        a, b = self.ab(w)
        if a == 0: return 1 if b > 0 else -1
        t = -b / a
        if lo < t < hi and min(t - lo, hi - t) > mpf(10) ** (-mp.dps // 2) * hi: return ('split', t)
        xm = (lo + hi) / 2
        return 1 if xm * a + b > 0 else -1
    def step(self, C, lo, hi):
        """first_found on interval: ('split', t) | ('move', C') | ('halt', kind)."""
        n = self.n; G = gram(C, self.U)
        prec = [[False] * n for _ in range(n)]
        for a in reversed(range(n)):
            for b in range(a + 1, n):
                prec[a][b] = G[a][b] != 0 or any(prec[a][r] and prec[r][b] for r in range(a + 1, b))
        for a, b in itertools.combinations(range(n), 2):
            al = G[a][b]
            if al <= 0 or any(prec[a][r] and prec[r][b] for r in range(a + 1, b)): continue
            L = [r for r in range(a + 1, b) if prec[r][b]]; R = [r for r in range(a + 1, b) if not prec[r][b]]
            rows = [C[i] for i in list(range(a)) + L + [a, b] + R + list(range(b + 1, n))]
            p = a + len(L)
            for moved, pivot in ((b, a), (a, b)):
                w2 = [2 * C[moved][k] - al * C[pivot][k] for k in range(n)]
                sg = self.sign(w2, lo, hi)
                if isinstance(sg, tuple): return sg
                if sg > 0:
                    r = [C[moved][k] - al * C[pivot][k] for k in range(n)]
                    sr = self.sign(r, lo, hi)
                    if isinstance(sr, tuple): return sr
                    v = [-x for x in r] if sr < 0 else r
                    rows[p], rows[p + 1] = (v, C[a]) if moved == b else (C[b], v)
                    return ('move', rows)
        obt = all(G[a][b] <= 0 for a in range(n) for b in range(a + 1, n))
        return ('halt', 'obtuse' if obt else 'stall')
    def start(self, lo, hi):
        """initial frames on subintervals: list of (C, lo, hi)."""
        out = [([[int(i == j) for j in range(self.n)] for i in range(self.n)], lo, hi)]
        for i in range(self.n):
            nxt = []
            for C, l, h in out:
                sg = self.sign(C[i], l, h)
                if isinstance(sg, tuple):
                    t = sg[1]; parts = [(l, t), (t, h)]
                else: parts = [(l, h)]
                for l2, h2 in parts:
                    sg2 = self.sign(C[i], l2, h2)
                    C2 = [row[:] for row in C]
                    if sg2 < 0: C2[i] = [-x for x in C2[i]]
                    nxt.append((C2, l2, h2))
            out = nxt
        return out

def explore(U, lo, hi, max_nodes, max_depth=10**9, report=True):
    P = Pencil(U)
    stack = [(C, l, h, 0) for C, l, h in P.start(lo, hi)]
    nodes = 0; halts = {}; live_by_depth = {}; deepest = []; prec_cut = 0
    while stack and nodes < max_nodes:
        C, l, h, d = stack.pop(); nodes += 1
        if h - l < mpf(10) ** (-mp.dps // 2 + 5) * h: prec_cut += 1; deepest.append((d, l, h, 'prec')); continue
        if d >= max_depth: deepest.append((d, l, h, 'depth')); continue
        r = P.step(C, l, h)
        if r[0] == 'split':
            t = r[1]; stack.append((C, t, h, d)); stack.append((C, l, t, d))
        elif r[0] == 'move':
            live_by_depth[d + 1] = live_by_depth.get(d + 1, 0) + 1
            stack.append((r[1], l, h, d + 1))
        else:
            halts[r[1]] = halts.get(r[1], 0) + 1
            deepest.append((d, l, h, r[1]))
    for C, l, h, d in stack: deepest.append((d, l, h, 'open'))
    deepest.sort(key=lambda t: -t[0])
    return P, nodes, halts, live_by_depth, deepest, prec_cut, len(stack)

EX = {
 'D':  [[1,2,2,-2,-3],[0,1,2,0,-3],[0,0,1,2,0],[0,0,0,1,-3],[0,0,0,0,1]],
 'E':  [[1,-1,-2,0,-2,2],[0,1,-2,-1,0,1],[0,0,1,0,0,0],[0,0,0,1,-2,2],[0,0,0,0,1,-2],[0,0,0,0,0,1]],
}

def random_22(seed, want_sign=None):
    import sympy
    X = sympy.symbols('X'); rng = random.Random(seed)
    while True:
        U = [[1 if i == j else (rng.randint(-4, 4) if j > i else 0) for j in range(4)] for i in range(4)]
        Um = sympy.Matrix(U); A = Um + Um.T
        co = [c for c in sympy.Poly(A.charpoly(X).as_expr(), X).all_coeffs() if c != 0]
        if len(co) != 5 or sum(1 for a, b in zip(co, co[1:]) if a * b < 0) != 2: continue
        p = (-Um.inv() * Um.T).charpoly(X).as_expr(); f = sympy.factor_list(p)
        if len(f[1]) != 1 or f[1][0][1] != 1: continue
        rho = max((complex(r) for r in sympy.Poly(p, X).nroots()), key=abs)
        if abs(rho) < 1.0001 or abs(rho.imag) > 1e-9: continue
        if want_sign is not None and (rho.real > 0) != (want_sign > 0): continue
        return U

if __name__ == '__main__':
    name = sys.argv[1]; lof, hif = mpf(sys.argv[2]), mpf(sys.argv[3]); mx = int(sys.argv[4])
    mp.dps = int(sys.argv[5]) if len(sys.argv) > 5 else 80
    if name.startswith('random'):
        _, seed, sg = name.split(':'); U = random_22(int(seed), int(sg))
    else: U = EX[name]
    n = len(U); s2 = mpf(2) ** (mpf(1) / (n + 1))
    P, nodes, halts, lbd, deepest, pc, op = explore(U, s2 * lof, s2 * hif, mx)
    print('U =', U, ' rho = %.6g' % float(P.rho), ' s^2 = %.10f' % float(s2))
    print('nodes', nodes, 'halts', halts, 'prec_cut', pc, 'open', op)
    ds = sorted(lbd); print('moves at depth (sampled):', [(d, lbd[d]) for d in ds if d in (1, 2, 5, 10, 20, 50, 100, 200, 500, 1000) or d == ds[-1]])
    for d, l, h, k in deepest[:12]:
        print('  depth %5d  %-6s  x in (%.15g, %.15g)  width %.3g  x/s^2 = %.12g' % (d, k, float(l), float(h), float(h - l), float((l + h) / 2 / s2)))
