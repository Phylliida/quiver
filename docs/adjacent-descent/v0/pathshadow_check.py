"""Check the path-shadow rule (prover-logs-4): for a height-sorted prefix S (size k >= 2) in state order, E = E_S,
P = E^{-1}, b = k - tr(P E^T); fire if b < 0, else with m = isqrt(b), w = m(1+m)^(k-2) fire if
sum_{i<j} (w - P_ij) h_i h_j < 0. Sound by the obtuse shadow; claimed complete with Pair + ICC + J for Z != 0."""
import sys, json, math
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent'); sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
exec(open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/kerB_test.py').read().split('\nrng =')[0])
import core
from mpmath import mp, mpf
mp.dps = int(sys.argv[2]) if len(sys.argv) > 2 else 80
def uinv(E):
    # inverse of an upper unitriangular integer matrix, exact
    k = len(E); P = [[int(i == j) for j in range(k)] for i in range(k)]
    for j in range(k):
        for i in range(j-1, -1, -1):
            P[i][j] = -sum(E[i][r]*P[r][j] for r in range(i+1, j+1))
    return P
def shadow(idx, C, U, h):
    idx = sorted(idx); k = len(idx); n = len(U)
    E = [[sum(C[a][i]*U[i][j]*C[b][j] for i in range(n) for j in range(n)) for b in idx] for a in idx]
    assert all(E[i][i] == 1 and all(E[i][j] == 0 for j in range(i)) for i in range(k))
    P = uinv(E); b = k - sum(P[i][j]*E[i][j] for i in range(k) for j in range(k))   # tr(P E^T)
    if b < 0: return 'b<0', b, None
    m = math.isqrt(b); w = m*(1+m)**(k-2); hs = [h[a] for a in idx]
    val = sum((w - P[i][j])*hs[i]*hs[j] for i in range(k) for j in range(i+1, k))
    scale = sum(hs)**2 * max(1, w, max(abs(P[i][j]) for i in range(k) for j in range(k)))
    return ('fire' if val < -mpf(10)**(-mp.dps//2)*scale else None), b, w
def run(U, cap):
    n = len(U); s = mpf(2)**(mpf(1)/(2*(n+1)))
    try: bv, err = core.beacon_rel(U, s)
    except Exception: return 'beacon exc', None, None
    if err: return 'beacon ' + err, None, None
    ht = lambda v: sum(v[k]*bv[k] for k in range(n))
    C = [[int(i == j) for j in range(n)] for i in range(n)]; C = [[-x for x in v] if ht(v) < 0 else v for v in C]
    for st in range(cap):
        h = [ht(c) for c in C]; order = sorted(range(n), key=lambda i: (h[i], i))
        for k in range(2, n+1):
            r, b, w = shadow(order[:k], C, U, h)
            if r: return 'fires:' + r, st, (k, b, w)
        nxt = first_found(C, bv, U)
        if nxt is None:
            G = mat(C, U); return ('obtuse' if all(G[a][b] <= 0 for a in range(n) for b in range(a+1, n)) else 'stall'), st, None
        C = nxt
    return 'cap', cap, None
EX = {'D': [[1,2,2,-2,-3],[0,1,2,0,-3],[0,0,1,2,0],[0,0,0,1,-3],[0,0,0,0,1]],
      'E': [[1,-1,-2,0,-2,2],[0,1,-2,-1,0,1],[0,0,1,0,0,0],[0,0,0,1,-2,2],[0,0,0,0,1,-2],[0,0,0,0,0,1]],
      'U8': [[1,-2,-1,-1,-1,-1,-1,1],[0,1,1,1,1,1,1,-3],[0,0,1,0,0,0,0,-1],[0,0,0,1,0,0,0,-1],[0,0,0,0,1,0,0,-1],[0,0,0,0,0,1,0,-1],[0,0,0,0,0,0,1,3],[0,0,0,0,0,0,0,1]]}
if sys.argv[1] == 'loops':
    for k, U in EX.items(): print(k, run(U, 2000), flush=True)
else:
    from collections import Counter
    f = {'yes': 'data_200.jsonl', 'yeslong': 'data_long_clean.jsonl'}[sys.argv[1]]
    cnt = Counter()
    for l in open('/home/bepis/math/quiver-mutation/user-impl/dataset/' + f):
        U = json.loads(l)['U']; r = run(U, 5000); cnt[r[0]] += 1
        if r[0].startswith('fires'): print('SOUNDNESS VIOLATION?', U, r, flush=True)
    print(dict(cnt), flush=True)
