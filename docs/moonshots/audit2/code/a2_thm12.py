"""Independent check of Theorems 1 and 2 of select/REPORT.md, and of the existence argument (stable frames).
Instances: random connected acyclic B0, random seed t = r_0 . s, B := B^t (connected, not acyclic, wild).
For B:
  F := source/sink flip class of the seed orientation of t (Theorem P), all classes enumerated;
  at every class: lambda_+ / lambda_- sign tests and G(O) != empty (mpmath, own code);
  Theorem 1: exactly one lambda_+ and one lambda_- passing class; both equal the Perron-rule output computed from
             the seed class and from a random class;
  existence: W_inf = lim Phi^{-m} C^{t;r_m} (sink rounds) has seed orientation O^+; W'_inf (source rounds) has O^-;
  Lemma D consequence (Thm 2(a)): V_tr = {x : z+_x z-_x < 0} = {x : p(l_x) q(l_x) > 0}, l_x = -d_x (dual of W_inf);
  Theorem 2: {O : G(O) != empty} = chain O^+ (+) cut(J), J initial segments of (V_tr, r), r = |z+/z-| at O^+.
Usage: python a2_thm12.py n trials maxlen seed [maxclasses]
"""
import sys, random, json, time
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/audit2/code')
from alib2 import *

import os
DPS = int(os.environ.get("A2DPS", "60")); TOL = mp.mpf(10) ** -(DPS // 2)

def stable_frame(B0, s, rounds, sign):
    n = len(B0); U0 = companion(B0, tuple(range(n))); Phi = coxeter(U0); Phii = inv_int(Phi)
    Ws = []; Pm = eye(n)
    for m in range(rounds + 1):
        path = (list(range(n)) if sign > 0 else list(range(n - 1, -1, -1))) * m + s
        B, C = [r[:] for r in B0], eye(n)
        for k in path: B, C = mutate_ext(B, C, k)
        Ws.append(mat_mul(Pm, C))
        Pm = mat_mul(Phii if sign > 0 else Phi, Pm)
    if Ws[-1] == Ws[-2] == Ws[-3]: return Ws[-1]
    return None

def analyse(B0, s, maxclasses):
    n = len(B0); Bt, Ct = [r[:] for r in B0], eye(n)
    for k in s: Bt, Ct = mutate_ext(Bt, Ct, k)
    out = dict(n=n, B0=upper(B0), s=s, B=upper(Bt))
    if not is_connected(Bt) or is_acyclic(Bt): out['skip'] = 'acyclic/disconnected'; return out
    so = seed_orientation(B0, Ct)
    if so is None: out['skip'] = 'no seed orientation'; return out
    Os = so[0]
    sp = spectral_O(Bt, Os, DPS)
    if sp is None: out['skip'] = 'not wild'; return out
    F = flip_class(n, Os, cap=maxclasses)
    if F is None: out['skip'] = 'too many classes'; return out
    out['classes'] = len(F)
    Pp, Pm, Gne = set(), set(), set(); data = {}
    for O in F:
        d = spectral_O(Bt, O, DPS); data[O] = d
        if lam_pass(Bt, O, d['lp'], TOL): Pp.add(O)
        if lam_pass(Bt, O, d['lm'], TOL): Pm.add(O)
        g = G_nonempty(Bt, O, d['lp'], d['lm'], TOL)
        if g is None: out['zero_lambda'] = True
        if g: Gne.add(O)
    out['npass+'] = len(Pp); out['npass-'] = len(Pm); out['nG'] = len(Gne)
    Ow = random.Random(len(s)).choice(sorted(F, key=lambda o: sorted(o)))
    rule = {}
    for tag, key in (('+', 'zp'), ('-', 'zm')):
        r1 = perron_orientation(Os, data[Os][key], TOL); r2 = perron_orientation(Ow, data[Ow][key], TOL)
        rule[tag] = r1
        out['rule_ok' + tag] = (r1 is not None and r1 == r2 and ({r1} == (Pp if tag == '+' else Pm)))
    # existence: stable frames
    Wp = stable_frame(B0, s, 14, +1); Wm = stable_frame(B0, s, 14, -1)
    if Wp is None or Wm is None: out['nostable'] = True
    else:
        Op = seed_orientation(B0, Wp)[0]; Om = seed_orientation(B0, Wm)[0]
        out['exist_ok+'] = (Pp == {Op}); out['exist_ok-'] = (Pm == {Om})
        # Lemma D consequence: V_tr via the lifts l_x = -d_x of the stable lambda_+ frame
        U0 = companion(B0, tuple(range(n))); Phi = mp.matrix(coxeter(U0))
        ev, ER = mp.eig(Phi)
        k = max(range(n), key=lambda i: mp.re(ev[i])); rho = mp.re(ev[k])
        def kv(A):
            v, _, _ = kernel_vec(A); v = list(v)
            return v if sum(v) > 0 else [-x for x in v]
        yp = kv(Phi - rho * mp.eye(n)); ym = kv(Phi - mp.eye(n) / rho)
        chi = lambda a, b: sum(a[i] * U0[i][j] * b[j] for i in range(n) for j in range(n))
        D = T(inv_int(mat_mul(U0, Wp))); lifts = [[-D[i][x] for i in range(n)] for x in range(n)]
        pq = [(-chi(ym, l), -chi(yp, l)) for l in lifts]
        Vtr_lift = {x for x in range(n) if pq[x][0] * pq[x][1] > 0}
        out['lifts_p_negative'] = all(p < 0 for p, q in pq)          # (=>): eps p(d) < 0, i.e. p(l) < 0
        Opl = next(iter(Pp)) if len(Pp) == 1 else None
        if Opl is not None:
            zp, zm = data[Opl]['zp'], data[Opl]['zm']
            Vtr = {x for x in range(n) if zp[x] * zm[x] < 0}
            out['Vtr_match'] = (Vtr == Vtr_lift); out['Vtr'] = len(Vtr)
            # r_x vs u(T_x): r_x / u(tau^{-1}... ) constant: r_x = |zp/zm|, u(l) = p(l)/q(l) for l = (tau^-1 T_x)[1]
            rat = [abs(zp[x] / zm[x]) / (pq[x][0] / pq[x][1]) for x in sorted(Vtr)]
            out['r_prop_u'] = (max(rat) - min(rat) < 1e-20 * max(rat)) if rat else True
            # Theorem 2 chain
            rr = {x: abs(zp[x] / zm[x]) for x in Vtr}
            order = sorted(Vtr, key=lambda x: rr[x]); groups = []
            for x in order:
                if groups and abs(rr[x] - rr[groups[-1][0]]) <= 1e-25 * rr[x]: groups[-1].append(x)
                else: groups.append([x])
            chain = [Opl]; J = set()
            for g in groups: J |= set(g); chain.append(reverse_cut(Opl, J))
            out['chain_ok'] = (set(chain) == Gne); out['groups'] = len(groups)
            out['count_ok'] = (len(Gne) == len(groups) + 1 - (1 if len(Vtr) == n else 0))
            out['Ominus_cut'] = (len(Pm) == 1 and next(iter(Pm)) == chain[-1])
    return out

if __name__ == '__main__':
    n, trials, maxlen, seed = map(int, sys.argv[1:5]); maxc = int(sys.argv[5]) if len(sys.argv) > 5 else 300
    rnd = random.Random(seed); agg = {}
    t0 = time.time()
    for tr in range(trials):
        B0 = random_acyclic(n, rnd); s = [rnd.randrange(n) for _ in range(rnd.randint(2, maxlen))]
        try: r = analyse(B0, s, maxc)
        except Exception as e:
            import traceback; r = dict(error=repr(e)[:200], tb=traceback.format_exc()[-400:], B0=upper(B0), s=s)
        print(json.dumps(r, default=str), flush=True)
        for k, v in r.items():
            if k in ('n', 'B0', 's', 'B', 'classes', 'nG', 'Vtr', 'groups', 'tb'): continue
            kk = '%s=%s' % (k, v) if not isinstance(v, (list,)) else k
            agg[kk] = agg.get(kk, 0) + 1
    print('AGG', json.dumps(agg, sort_keys=True), 't=%.1f' % (time.time() - t0))
