"""On random YES instances (known seed order): for EVERY class of Lambda(B) and many theta (grid + random + points of
G), run the own descent and check (Theorem 3 of 'classes' + Theorem W of 'window'):
  - descent ends obtuse with triangular Gram (never stuck / zero / non-triangular / cap);
  - W(a): Certify(Gamma, m) succeeds  <=>  theta rho^{2m} in G(lambda), for |m| <= 3;
  - W(c): at the seed class G != empty, and every sampled theta in G certifies at m = 0;
  - consequence: G(lambda) != empty  <=> lambda certifies for some (theta, m);
  - Theorem P: seed order in Lambda(B)."""
import sys, random, json
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/audit/code')
from alib import *
seed = int(sys.argv[1]); ntr = int(sys.argv[2]); rng = random.Random(seed)
mp.mp.dps = 100
tot = dict(inst=0, classes=0, desc=0, bad_outcome=0, Wa_tests=0, Wa_fail=0, Gtheta=0, Gtheta_fail=0,
           seed_not_in_Lambda=0, seedG_empty=0, Gne_nocert=0, minmargin=1.0, nonwild_class=0)
bad = []
def inG(sp, th):
    eps = [int(mp.sign(x)) for x in sp.phi(th)]
    return st_ok(sp.U, eps) or st_ok(sp.U, [-e for e in eps])
for trial in range(ntr):
    n = rng.choice([3, 4, 4, 5, 5]); W = rng.choice([1, 2, 2, 3])
    B0 = rand_acyclic(n, W, rng); L = rng.randint(1, 8)
    B, C, path = random_seed(B0, L, rng)
    sig, X = seed_order(B0, C)
    U0s = companion(B, sig); sp0 = Spec(U0s)
    if sp0.type != 'wild': continue
    tot['inst'] += 1
    cls = Lambda_classes(B); someG = False
    O_sig = orientation(B, sig)
    if O_sig not in [orientation(B, o) for o in cls]: tot['seed_not_in_Lambda'] += 1; bad.append(('P', upper(B))); continue
    for lam in cls:
        tot['classes'] += 1
        U = companion(B, lam); sp = Spec(U); c = coxeter(U)
        if sp.type != 'wild': tot['nonwild_class'] += 1; bad.append(('nonwild', upper(B), lam)); continue
        Gs = G_set(sp); someG = someG or bool(Gs); is_seed_class = orientation(B, lam) == O_sig
        if is_seed_class and not Gs: tot['seedG_empty'] += 1; bad.append(('seedGempty', upper(B), lam))
        ell = 2 * mp.log(sp.rho)
        thetas = [sp.rho ** (mp.mpf(2 * j) / (2 * n + 1)) for j in range(1, 2 * n + 1)]
        thetas += [mp.exp(ell * mp.mpf(rng.uniform(-2.5, 2.5))) for _ in range(3)]
        Gpts = []
        for lo, hi in Gs:
            if hi == mp.inf: Gpts += [lo * (1 + 5 * mp.mpf(rng.random())) + mp.mpf(rng.random()), (lo + 1) * 40 * mp.mpf(rng.random() + 0.5)]
            elif lo == 0: Gpts += [hi * mp.mpf(rng.uniform(0.05, 0.95)), hi * mp.mpf(rng.uniform(0.001, 0.05))]
            else: Gpts += [lo + (hi - lo) * mp.mpf(rng.uniform(0.05, 0.95)) for _ in range(2)]
        certified_any = False
        for th in thetas + Gpts:
            d = descent(U, sp.phi(th), N_cap=20000); tot['desc'] += 1
            tot['minmargin'] = min(tot['minmargin'], float(d['margin']))
            pi = triangular_obtuse(U, d['G']) if d['kind'] == 'obtuse' else None
            if pi is None:
                tot['bad_outcome'] += 1; bad.append(('outcome', d['kind'], upper(B), lam, float(th))); continue
            for m in range(-3, 4):
                e = certify_m(U, c, d['G'], m); g = inG(sp, th * sp.rho ** (2 * m))
                tot['Wa_tests'] += 1
                if (e is not None) != g: tot['Wa_fail'] += 1; bad.append(('Wa', upper(B), lam, float(th), m))
                if e is not None: certified_any = True
        for th in Gpts:
            d = descent(U, sp.phi(th), N_cap=20000)
            tot['Gtheta'] += 1
            if d['kind'] != 'obtuse' or triangular_obtuse(U, d['G']) is None or certify_m(U, c, d['G'], 0) is None:
                tot['Gtheta_fail'] += 1; bad.append(('Gtheta', upper(B), lam, float(th)))
        if Gs and not certified_any: tot['Gne_nocert'] += 1; bad.append(('Gne_nocert', upper(B), lam))
    if not someG: tot['noG_any_class'] = tot.get('noG_any_class', 0) + 1; bad.append(('NOG', upper(B)))
print(json.dumps(tot)); print('bad:', bad[:40])
