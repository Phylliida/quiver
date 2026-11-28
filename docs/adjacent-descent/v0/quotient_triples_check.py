"""Check prover-logs-5 rules: the inverse-Euler quotient rule on height-sorted prefixes (r >= 2):
F = 2r + tr(c_E), c_E = -E^{-1}E^T; fire if J <= 0, F < r, or (r-1)^(r-1) J^2 > F^(r-1) H^2 (H = sum h^2);
and the flip rule at the selected move: m' = alpha p - m (alpha >= 2), u = 2m - alpha p, fire if some other k has
A(p,k) <= -2 and A(u, p+k) > 0. Compared with the path-shadow rule of prover-logs-4."""
import sys, json, math
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent'); sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
exec(open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/kerB_test.py').read().split('\nrng =')[0])
exec('def uinv' + open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/v0/pathshadow_check.py').read().split('\ndef run(')[0].split('def uinv', 1)[1])
import core
from mpmath import mp, mpf
mp.dps = int(sys.argv[2]) if len(sys.argv) > 2 else 120
TOL = lambda: mpf(10)**(-mp.dps//2)
def quotient(idx, C, U, h):
    idx = sorted(idx); r = len(idx); n = len(U)
    E = [[sum(C[a][i]*U[i][j]*C[b][j] for i in range(n) for j in range(n)) for b in idx] for a in idx]
    P = uinv(E); trPEt = sum(P[i][j]*E[i][j] for i in range(r) for j in range(r))
    F = 2*r - trPEt                                   # tr c_E = -tr(P E^T)
    hs = [h[a] for a in idx]; H = sum(x*x for x in hs)
    J = sum(hs[i]*P[i][j]*hs[j] for i in range(r) for j in range(r))
    if F < r: return 'F<r'
    if J <= TOL()*H*max(1, max(abs(P[i][j]) for i in range(r) for j in range(r))): return 'J<=0'
    if (r-1)**(r-1)*J*J > F**(r-1)*H*H*(1 + TOL()): return 'quot'
    return None
def flip_fires(C, nxt, U):
    n = len(U); A0 = [[U[i][j]+U[j][i] for j in range(n)] for i in range(n)]
    Af = lambda x, y: sum(x[p]*A0[p][q]*y[q] for p in range(n) for q in range(n))
    old = [tuple(v) for v in C]; new = [tuple(v) for v in nxt]
    m = [v for v in old if v not in new]; mp_ = [v for v in new if v not in old]
    if len(m) != 1 or len(mp_) != 1: return None
    m, mp_ = list(m[0]), list(mp_[0]); s = [m[i] + mp_[i] for i in range(n)]   # flip: m' = alpha p - m
    for p in C:
        if p == m: continue
        nz = [i for i in range(n) if p[i] != 0]
        al = s[nz[0]] // p[nz[0]] if s[nz[0]] % p[nz[0]] == 0 else 0
        if al >= 2 and all(s[i] == al*p[i] for i in range(n)):
            u = [2*m[i] - al*p[i] for i in range(n)]
            for k in C:
                if k == m or k == p: continue
                if Af(p, k) <= -2 and Af(u, [p[i]+k[i] for i in range(n)]) > 0: return 'flip'
            return None
    return None
def run(U, cap):
    n = len(U); s = mpf(2)**(mpf(1)/(2*(n+1)))
    try: bv, err = core.beacon_rel(U, s)
    except Exception: return 'beacon exc', None
    if err: return 'beacon ' + err, None
    ht = lambda v: sum(v[k]*bv[k] for k in range(n))
    C = [[int(i == j) for j in range(n)] for i in range(n)]; C = [[-x for x in v] if ht(v) < 0 else v for v in C]
    first = {}
    for st in range(cap):
        h = [ht(c) for c in C]; order = sorted(range(n), key=lambda i: (h[i], i))
        import itertools
        for S in [order[:k] for k in range(2, n+1)] + [list(T) for T in itertools.combinations(range(n), 3)]:
            q = quotient(S, C, U, h)
            if q and q not in first: first[q] = (st, len(S))
            ps, _, _ = shadow(S, C, U, h)
            if ps and 'pathshadow' not in first: first['pathshadow'] = (st, len(S))
        nxt = first_found(C, bv, U)
        if nxt is None:
            G = mat(C, U); return ('obtuse' if all(G[a][b] <= 0 for a in range(n) for b in range(a+1, n)) else 'stall'), (st, first)
        if 'flip' not in first and flip_fires(C, nxt, U): first['flip'] = (st, None)
        if len(first) >= 3 and sys.argv[1] == 'loops': return 'stopped', (st, first)
        C = nxt
    return 'cap', (cap, first)
EX = {'D': [[1,2,2,-2,-3],[0,1,2,0,-3],[0,0,1,2,0],[0,0,0,1,-3],[0,0,0,0,1]],
      'E': [[1,-1,-2,0,-2,2],[0,1,-2,-1,0,1],[0,0,1,0,0,0],[0,0,0,1,-2,2],[0,0,0,0,1,-2],[0,0,0,0,0,1]],
      'U8': [[1,-2,-1,-1,-1,-1,-1,1],[0,1,1,1,1,1,1,-3],[0,0,1,0,0,0,0,-1],[0,0,0,1,0,0,0,-1],[0,0,0,0,1,0,0,-1],[0,0,0,0,0,1,0,-1],[0,0,0,0,0,0,1,3],[0,0,0,0,0,0,0,1]]}
if sys.argv[1] == 'loops':
    for k, U in EX.items(): print(k, run(U, 300), flush=True)
else:
    from collections import Counter
    f = {'yes': 'data_200.jsonl', 'yeslong': 'data_long_clean.jsonl'}[sys.argv[1]]
    cnt = Counter()
    for l in open('/home/bepis/math/quiver-mutation/user-impl/dataset/' + f):
        U = json.loads(l)['U']; r = run(U, 5000); cnt[r[0]] += 1
        if r[1] and r[1][1]: print('SOUNDNESS VIOLATION?', U, r, flush=True)
    print(dict(cnt), flush=True)
