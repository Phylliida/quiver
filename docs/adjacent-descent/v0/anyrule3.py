"""Any-rule exploration of an isolated rank-3 frame: all admissible moves (wiggle-adjacent, alpha>0, sigma or
sigma^-1, height strictly decreases) plus nothing else. Random rule and bounded DFS for the longest run.
usage: python3 anyrule3.py x y z npsi seed"""
import sys, random, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/v0')
from mpmath import mp, mpf
import ff

def moves(C, psi, U):
    n = len(C); G = ff.gram(C, U)
    prec = [[False]*n for _ in range(n)]
    for a in reversed(range(n)):
        for b in range(a+1, n):
            prec[a][b] = G[a][b] != 0 or any(prec[a][r] and prec[r][b] for r in range(a+1, b))
    out = []
    tol = 1 - mpf(10)**(-(mp.dps//2))
    for a, b in itertools.combinations(range(n), 2):
        al = G[a][b]
        if al <= 0 or any(prec[a][r] and prec[r][b] for r in range(a+1, b)): continue
        L = [r for r in range(a+1, b) if prec[r][b]]; R = [r for r in range(a+1, b) if not prec[r][b]]
        p = a + len(L)
        for moved, pivot in ((b, a), (a, b)):
            r = [C[moved][k] - al*C[pivot][k] for k in range(len(C[0]))]
            hr = ff.ht(r, psi)
            if abs(hr) < ff.ht(C[moved], psi)*tol:
                rows = [C[i] for i in list(range(a)) + L + [a, b] + R + list(range(b+1, n))]
                v = [-x for x in r] if hr < 0 else r
                rows[p], rows[p+1] = (v, C[a]) if moved == b else (C[b], v)
                out.append(rows)
    return out

def longest(C, psi, U, depth, budget):
    # DFS longest path, capped
    best = 0; stack = [(C, 0)]; nodes = 0
    while stack and nodes < budget:
        S, d = stack.pop(); nodes += 1
        best = max(best, d)
        if d >= depth: continue
        for T in moves(S, psi, U): stack.append((T, d+1))
    return best, nodes

if __name__ == '__main__':
    x, y, z, npsi, seed = map(int, sys.argv[1:6])
    U = [[1, x, y], [0, 1, z], [0, 0, 1]]
    A = [[U[i][j]+U[j][i] for j in range(3)] for i in range(3)]
    exec(open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/v0/block3.py').read().split('x, y, z, T, seed')[0].split('import ff')[1])
    rng = random.Random(seed); mp.dps = 40; overall = 0
    for t in range(npsi):
        while True:
            q = [rng.gauss(0, 1) for _ in range(3)]
            if iso_ok(q, A): break
        psi = [mpf(c) for c in q]
        C0 = [[-v for v in e] if ff.ht(e, psi) < 0 else e for e in ([1,0,0],[0,1,0],[0,0,1])]
        b, nodes = longest(C0, psi, U, 60, 20000)
        overall = max(overall, b)
        if b >= 30: print('LONG', q, b, nodes, flush=True)
    print((x, y, z), 'C=', x*x+y*y+z*z-x*y*z, 'max any-rule depth', overall)
