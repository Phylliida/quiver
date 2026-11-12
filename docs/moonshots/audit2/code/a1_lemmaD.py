"""Lemma D, weak and strong form, exact integer checks (independent code).
For acyclic B0 (topologically labelled, arrows i->j for i<j) and a seed t = r_0 . s:
  r_m := root reached from r_0 by m rounds of sink mutations mu_{n-1},...,mu_0 (cluster Sigma_m[1], Sigma_m = tau^-m Sigma_0),
  C^{t;r_m} := c-vectors of t relative to r_m (path [0..n-1]*m + s from r_m), W_m := Phi^{-m} C^{t;r_m} (in K_0(D)),
  d^(m) := right chi_0-dual basis of W_m, i.e. D_m = (U0 W_m)^{-T}.
Checks:
  (W) weak form: Phi^m(-d^(m)_k) in Delta^+ u {-[P_i]}  (eps = -1, lifts in mod H v H[1] after transport);
      also the opposite convention (eps = +1) is recorded, to see that it fails.
  (S) strong form / cross-root compatibility: for each k, either d^(m+1)_k = d^(m)_k, or
      -d^(m)_k = Phi^{-m}[P_i] for some i (lift in Sigma_m) and d^(m+1)_k = -Phi^{-1} d^(m)_k.
  (E) stabilisation: W_m constant for m >= m0 (existence part of Theorem 1, lambda_+ side), and the same with source
      rounds r'_m, W'_m := Phi^m C^{t;r'_m} (lambda_- side).
Usage: python a1_lemmaD.py n trials maxlen M seed
"""
import sys, random, json, time
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/audit2/code')
from alib2 import *

def run(n, trials, maxlen, M, seed):
    rnd = random.Random(seed)
    st = dict(n=n, seeds=0, weak_ok=0, weak_bad=0, epsplus_ok=0, strong_ok=0, strong_bad=0, stab_p=0, nostab_p=0,
              stab_m=0, nostab_m=0, m0max_p=0, m0max_m=0)
    bad = []
    for tr in range(trials):
        B0 = random_acyclic(n, rnd)
        U0 = companion(B0, tuple(range(n))); S0 = sym(U0); Phi = coxeter(U0); Phii = inv_int(Phi)
        U0iT = T(inv_int(U0)); P = [[U0iT[i][j] for i in range(n)] for j in range(n)]   # P[j] = [P_j]
        Ppow = {}
        def PhiPow(m):
            if m not in Ppow:
                if m == 0: Ppow[m] = eye(n)
                elif m > 0: Ppow[m] = mat_mul(Phi, PhiPow(m - 1))
                else: Ppow[m] = mat_mul(Phii, PhiPow(m + 1))
            return Ppow[m]
        s = [rnd.randrange(n) for _ in range(rnd.randint(1, maxlen))]
        def cvec(path):
            B, C = [r[:] for r in B0], eye(n)
            for k in path: B, C = mutate_ext(B, C, k)
            return B, C
        Bt = None; prevD = None; Ws = []
        for m in range(M + 1):
            Bm, C = cvec(list(range(n)) * m + s)
            if Bt is None: Bt = Bm
            assert Bm == Bt, 'B^t depends on the root?'
            W = mat_mul(PhiPow(-m), C); Ws.append(W)
            D = T(inv_int(mat_mul(U0, W)))                     # columns d_k
            d = [[D[i][k] for i in range(n)] for k in range(n)]
            st['seeds'] += 1
            # weak form, transported back by Phi^m
            okw = True; okp = True
            for k in range(n):
                v = [-x for x in mat_mul(PhiPow(m), [[y] for y in d[k]])[i][0] for i in range(n)] if False else None
                col = mat_mul(PhiPow(m), [[y] for y in d[k]]); v = [-col[i][0] for i in range(n)]
                if not ((all(x >= 0 for x in v) and is_real_root(v, S0)) or any(v == [-y for y in P[j]] for j in range(n))): okw = False
                w = [-x for x in v]
                if not ((all(x >= 0 for x in w) and is_real_root(w, S0)) or any(w == [-y for y in P[j]] for j in range(n))): okp = False
            st['weak_ok' if okw else 'weak_bad'] += 1; st['epsplus_ok'] += okp
            if not okw and len(bad) < 5: bad.append(dict(kind='weak', B0=upper(B0), s=s, m=m))
            if prevD is not None:
                oks = True
                for k in range(n):
                    if d[k] == prevD[k]: continue
                    # changed: previous lift must be in Sigma_{m-1}: -d^(m-1)_k = Phi^{-(m-1)} [P_i]
                    pm = mat_mul(PhiPow(-(m - 1)), T(P))   # columns Phi^{-(m-1)}[P_i]
                    cand = [[pm[r][i] for r in range(n)] for i in range(n)]
                    neg = [-x for x in prevD[k]]
                    expect = mat_mul(Phii, [[-x] for x in prevD[k]]); expect = [expect[r][0] for r in range(n)]
                    if not (neg in cand and d[k] == expect): oks = False
                st['strong_ok' if oks else 'strong_bad'] += 1
                if not oks and len(bad) < 5: bad.append(dict(kind='strong', B0=upper(B0), s=s, m=m))
            prevD = d
        # stabilisation (lambda_+ side)
        m0 = next((m for m in range(M + 1) if all(Ws[j] == Ws[M] for j in range(m, M + 1))), None)
        if m0 is not None and m0 < M - 1: st['stab_p'] += 1; st['m0max_p'] = max(st['m0max_p'], m0)
        else: st['nostab_p'] += 1
        # lambda_- side: source rounds
        Wm = []
        for m in range(M + 1):
            path = list(range(n - 1, -1, -1)) * m + s
            Bm, C = cvec(path)
            assert Bm == Bt
            Wm.append(mat_mul(PhiPow(m), C))
        m0 = next((m for m in range(M + 1) if all(Wm[j] == Wm[M] for j in range(m, M + 1))), None)
        if m0 is not None and m0 < M - 1: st['stab_m'] += 1; st['m0max_m'] = max(st['m0max_m'], m0)
        else: st['nostab_m'] += 1
    return st, bad

if __name__ == '__main__':
    n, trials, maxlen, M, seed = map(int, sys.argv[1:6])
    t0 = time.time(); st, bad = run(n, trials, maxlen, M, seed)
    st['t'] = round(time.time() - t0, 1)
    print(json.dumps(st)); [print('BAD', json.dumps(b)) for b in bad]
