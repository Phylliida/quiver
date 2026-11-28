"""Check the Euler-inverse rule J(S) = h_S E_S^{-1} h_S^T <= 0 (PROVER-INSIGHTS R4.1) on loops and YES runs.
S ranges over height-sorted prefixes and all triples; E_S is the chi-Gram of S in state order."""
import sys, json, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent'); sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
exec(open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/kerB_test.py').read().split('\nrng =')[0])
import core
from mpmath import mp, mpf
mp.dps = 80
def J(idx, C, U, h):
    idx = sorted(idx); k = len(idx)
    E = [[sum(C[a][i]*U[i][j]*C[b][j] for i in range(len(U)) for j in range(len(U))) for b in idx] for a in idx]
    hs = [h[a] for a in idx]
    # solve x E = hs (E upper unitriangular): x_j = hs_j - sum_{i<j} x_i E_ij
    x = []
    for j in range(k): x.append(hs[j] - sum(x[i]*E[i][j] for i in range(j)))
    return sum(x[j]*hs[j] for j in range(k))
def run(U, cap):
    n = len(U); s = mpf(2)**(mpf(1)/(2*(n+1)))
    bv, err = core.beacon_rel(U, s)
    if err: return 'beacon ' + err, None
    ht = lambda v: sum(v[k]*bv[k] for k in range(n))
    C = [[int(i == j) for j in range(n)] for i in range(n)]; C = [[-x for x in v] if ht(v) < 0 else v for v in C]
    for st in range(cap):
        h = [ht(c) for c in C]; order = sorted(range(n), key=lambda i: (h[i], i))
        sets = [order[:k] for k in range(2, n)] + [list(T) for T in itertools.combinations(range(n), 3)]
        if any(J(S, C, U, h) <= mpf(10)**(-mp.dps//2) * max(h[i] for i in S)**2 for S in sets): return 'J fires', st
        nxt = first_found(C, bv, U)
        if nxt is None:
            G = mat(C, U); return ('obtuse' if all(G[a][b] <= 0 for a in range(n) for b in range(a+1, n)) else 'stall'), st
        C = nxt
    return 'cap', cap
EX = {'D': [[1,2,2,-2,-3],[0,1,2,0,-3],[0,0,1,2,0],[0,0,0,1,-3],[0,0,0,0,1]],
      'E': [[1,-1,-2,0,-2,2],[0,1,-2,-1,0,1],[0,0,1,0,0,0],[0,0,0,1,-2,2],[0,0,0,0,1,-2],[0,0,0,0,0,1]],
      'U8': [[1,-2,-1,-1,-1,-1,-1,1],[0,1,1,1,1,1,1,-3],[0,0,1,0,0,0,0,-1],[0,0,0,1,0,0,0,-1],[0,0,0,0,1,0,0,-1],[0,0,0,0,0,1,0,-1],[0,0,0,0,0,0,1,3],[0,0,0,0,0,0,0,1]]}
if sys.argv[1] == 'loops':
    for k, U in EX.items(): print(k, run(U, 300))
else:
    from collections import Counter
    cnt = Counter()
    for l in open('/home/bepis/math/quiver-mutation/user-impl/dataset/data_200.jsonl'):
        U = json.loads(l)['U']; r = run(U, 3000); cnt[r[0]] += 1
        if r[0] == 'J fires': print('SOUNDNESS VIOLATION?', U, r)
    print(dict(cnt))
