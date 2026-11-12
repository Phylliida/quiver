"""(1) classes Thm 1/2: T_x^T X_O T_x = X_O' (x source, O' = O flipped at x), c_O = -T_{v1}...T_{vn} (topological
order), and the local formula for lam_+ after a flip; vertex coordinates.  (2) descent Thm H': along every greedy
descent at generic theta (any class of Lambda(B) of a YES instance), D = sum of depths w.r.t. the FINAL chamber drops
by >= 1 per step; steps <= D0 - n."""
import sys, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/audit/code')
from alib import *
rng = random.Random(int(sys.argv[1])); mp.mp.dps = 80
def Xmat(B, order):
    n = len(B); pos = {v: i for i, v in enumerate(order)}
    return [[1 if x == y else (-B[x][y] if pos[x] < pos[y] else 0) for y in range(n)] for x in range(n)]
def Tx(B, x):
    n = len(B); T = eye(n)
    for u in range(n): T[x][u] += B[x][u]
    return T
st = dict(T_ok=0, T_bad=0, cox_ok=0, cox_bad=0, lam_ok=0, lam_bad=0, desc=0, steps=0, Hp_bad=0, ratio_max=0.0, depth_none=0)
for trial in range(int(sys.argv[2])):
    n = rng.choice([3, 4, 5]); B0 = rand_acyclic(n, rng.choice([1, 2, 3]), rng); B, C, _ = random_seed(B0, rng.randint(1, 7), rng)
    order = list(range(n)); rng.shuffle(order)
    X = Xmat(B, order); x = order[0]; Xp = Xmat(B, order[1:] + [x]); T = Tx(B, x)
    if mm(mm(tr(T), X), T) == Xp: st['T_ok'] += 1
    else: st['T_bad'] += 1
    # c_O = -T_{v1} ... T_{vn}: successive flips of v1, v2, ... (each a source at its turn)
    P = eye(n); cur = order[:]
    for v in order:
        assert cur[0] == v; P = mm(P, Tx(B, v)); cur = cur[1:] + [v]
    cO = [[-a for a in r] for r in mm(int_inv(X), tr(X))]
    if [[-a for a in r] for r in P] == cO: st['cox_ok'] += 1
    else: st['cox_bad'] += 1
    # local formula for lam_+ (vertex coordinates): lam(e_y) = z_y - sum_{x' ->_O y} b_{x'y} z_{x'}, z' = D_x(-rho) z
    sp = Spec(companion(B, order))
    if sp.type == 'wild':
        rho = sp.rho; Xm = mp.matrix(X); M_ = Xm + rho * Xm.T
        # kernel vector z of X + rho X^T
        U_, S_, V_ = mp.svd_r(M_); z = [V_[n - 1, i] for i in range(n)]
        zp = [(-rho) * z[i] if i == x else z[i] for i in range(n)]
        lam_new = [sum(zp[a] * Xp[a][y] for a in range(n)) for y in range(n)]
        # actual left rho-eigenvector at the rotated order, in vertex coordinates
        Up = companion(B, order[1:] + [x]); spp = Spec(Up); pos = order[1:] + [x]
        act = [None] * n
        for a, v in enumerate(pos): act[v] = spp.lp[a]
        r = [lam_new[i] / act[i] for i in range(n)]
        if max(abs(t / r[0] - 1) for t in r) < mp.mpf(10) ** (-40): st['lam_ok'] += 1
        else: st['lam_bad'] += 1
    # H'
    if sp.type != 'wild': continue
    cls = Lambda_classes(B)
    for lam in cls[:3]:
        U = companion(B, lam); s2 = Spec(U)
        if s2.type != 'wild': continue
        th = mp.exp(2 * mp.log(s2.rho) * mp.mpf(rng.uniform(-1.5, 1.5)))
        d = descent(U, s2.phi(th), record=True)
        if d['kind'] != 'obtuse': continue
        Gf = d['G']; st['desc'] += 1; st['steps'] += d['steps']
        def D(G):
            ds = [depth_in(Gf, U, g) for g in G]
            return None if any(t is None for t in ds) else sum(ds)
        prev = D(eye(n))
        if prev is None: st['depth_none'] += 1; continue
        D0 = prev
        seq = [prev]
        for (i, j, al, e, Gbefore) in (d['trace'][1:] + [(None, None, None, None, Gf)] if d['steps'] else []):
            cur = D(Gbefore); seq.append(cur)
            if cur is None or cur > prev - 1:
                st['Hp_bad'] += 1
                print('H-prime issue', upper(B), lam, float(th), 'seq', seq, 'n', n, 'steps', d['steps'], flush=True)
            prev = cur
        if d['steps'] > D0 - n: st['Hp_bad'] += 1
        if D0 > n: st['ratio_max'] = max(st['ratio_max'], d['steps'] / (D0 - n))
print(st)
