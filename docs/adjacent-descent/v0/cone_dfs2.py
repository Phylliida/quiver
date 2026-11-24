# usage: python3 cone_dfs2.py X Y Z TIME_LIMIT MAX_SAME_PAIR_RUN   (rank-3 block U=[[1,X,Y],[0,1,Z],[0,0,1]])
# Faster cone-splitting DFS (rank-3 block, unknown psi): incremental float cone clipping (mpmath, normalized rays).
import sys, itertools, time
from mpmath import mp, mpf
mp.dps = 80
EPS = mpf(10)**-60
def nrm(v):
    m = max(abs(x) for x in v); return [x/m for x in v]
def clip(rays, cons):
    for c in cons:
        c = nrm([mpf(x) for x in c])
        vals = [sum(r[k]*c[k] for k in range(3)) for r in rays]
        if all(t > EPS for t in vals): continue
        out = []; m = len(rays)
        for i in range(m):
            r1, r2, a, b = rays[i], rays[(i+1) % m], vals[i], vals[(i+1) % m]
            if a > -EPS: out.append(r1)
            if (a > EPS and b < -EPS) or (a < -EPS and b > EPS):
                out.append(nrm([abs(b)*r1[k] + abs(a)*r2[k] for k in range(3)]))
        rays = out
        if len(rays) < 3: return None
    cen = nrm([sum(r[k] for r in rays) for k in range(3)])
    for c in cons:
        c = nrm([mpf(x) for x in c])
        if sum(cen[k]*c[k] for k in range(3)) <= EPS: return None
    return rays
def gram(C, U): return [[sum(C[a][i]*U[i][j]*C[b][j] for i in range(3) for j in range(3)) for b in range(3)] for a in range(3)]
def branches(C, U):
    G = gram(C, U); n = 3
    prec = [[False]*n for _ in range(n)]
    for a in reversed(range(n)):
        for b in range(a+1, n):
            prec[a][b] = G[a][b] != 0 or any(prec[a][r] and prec[r][b] for r in range(a+1, b))
    out = []; pre = []
    for a, b in itertools.combinations(range(n), 2):
        al = G[a][b]
        if al <= 0 or any(prec[a][r] and prec[r][b] for r in range(a+1, b)): continue
        L = [r for r in range(a+1, b) if prec[r][b]]; R = [r for r in range(a+1, b) if not prec[r][b]]
        order = list(range(a)) + L + [a, b] + R + list(range(b+1, n)); p = a + len(L)
        for moved, pivot in ((b, a), (a, b)):
            dec = [2*C[moved][k] - al*C[pivot][k] for k in range(3)]
            r = [C[moved][k] - al*C[pivot][k] for k in range(3)]
            for sg in (1, -1):
                v = [sg*t for t in r]; rows = [C[i] for i in order]
                rows[p], rows[p+1] = (v, C[a]) if moved == b else (C[b], v)
                out.append((pre + [dec, v], rows, (a, b, moved == b, al, sg)))
            pre = pre + [[-t for t in dec]]
    return out
def key(x): return x[:2]
U = [[1, int(sys.argv[1]), int(sys.argv[2])], [0, 1, int(sys.argv[3])], [0, 0, 1]]
TL = float(sys.argv[4]); MAXRUN = int(sys.argv[5]); t0 = time.time()
stack = []
init = [[mpf(1),0,0],[0,mpf(1),0],[0,0,mpf(1)]]
for sg in itertools.product((1, -1), repeat=3):
    C0 = [[sg[i]*int(i == j) for j in range(3)] for i in range(3)]
    rays = clip([[mpf(1),mpf(0),mpf(0)],[mpf(0),mpf(1),mpf(0)],[mpf(0),mpf(0),mpf(1)], [mpf(-1),mpf(0),mpf(0)]][:3], [])
    # start from the octant given by sg
    rays = [[mpf(sg[0]),0,0],[0,mpf(sg[1]),0],[0,0,mpf(sg[2])]]
    stack.append((C0, rays, [], 0, 0))
best = (0, None); nodes = 0
while stack and time.time() - t0 < TL:
    C, rays, path, ph, run = stack.pop(); nodes += 1
    for bcons, newC, info in branches(C, U):
        r = clip(rays, bcons)
        if r is None: continue
        nph = ph + (1 if path and key(path[-1]) != key(info) else 0)
        nrun = run + 1 if path and key(path[-1]) == key(info) else 1
        if nrun > MAXRUN: continue
        npath = path + [info]
        if nph > best[0]: best = (nph, (npath, r))
        stack.append((newC, r, npath, nph, nrun))
print('U', U, 'nodes', nodes, 'max phases', best[0], 'steps', len(best[1][0]) if best[1] else 0, 'time %.0fs' % (time.time()-t0))
if best[1]:
    rr = best[1][1]; c = nrm([sum(r[k] for r in rr) for k in range(3)])
    print('psi ~', [mp.nstr(x, 12) for x in c]); print('moves', best[1][0][:6], '...', best[1][0][-8:])

# ---- replay the best path at the centroid psi and test Pair / ICC / TS at every state ----
import random
rng = random.Random(1)
samples = []
if best[1]:
    rr0 = best[1][1]
    samples = [nrm([sum(r[k] for r in rr0) for k in range(3)])]
for psi in samples:
    path = best[1][0]
    A = [[U[i][j]+U[j][i] for j in range(3)] for i in range(3)]
    Af = lambda x, y: sum(x[p]*A[p][q]*y[q] for p in range(3) for q in range(3))
    ht = lambda v: sum(v[k]*psi[k] for k in range(3))
    C = [[(1 if ht([int(i==j) for j in range(3)]) > 0 else -1)*int(i == j) for j in range(3)] for i in range(3)]
    fire = {}
    for st, info in enumerate(path + [None]):
        G = [[Af(C[i], C[j]) for j in range(3)] for i in range(3)]; h = [ht(c) for c in C]
        if 'pair' not in fire and any(h[i]**2 + h[j]**2 - G[i][j]*h[i]*h[j] <= 0 for i in range(3) for j in range(i+1, 3)): fire['pair'] = st
        zs = []; zn = []
        for i in range(3):
            for j in range(i+1, 3):
                if G[i][j] <= -2: zs.append([C[i][k]+C[j][k] for k in range(3)])
                elif G[i][j] == 2:
                    d = [C[i][k]-C[j][k] for k in range(3)]; zn.append(d if ht(d) > 0 else [-t for t in d])
        if 'icc' not in fire and any(Af(zs[a], zs[b]) > 0 for a in range(len(zs)) for b in range(a+1, len(zs))): fire['icc'] = st; fire['icc_kind'] = 'pure integer (psi-independent)'
        allz = zs + zn
        if 'icc' not in fire and any(Af(allz[a], allz[b]) > 0 for a in range(len(allz)) for b in range(a+1, len(allz))): fire['icc'] = st; fire['icc_kind'] = 'uses null orientation'
        if info is None: break
        found = None
        for bcons, newC, inf2 in branches(C, U):
            if inf2 == info and all(sum(c[k]*psi[k] for k in range(3)) > 0 for c in bcons): found = newC; break
        if found is None: print('replay diverged at', st); break
        C = found
    print('replay', len(path), 'steps; first firing', fire, ' min height', mp.nstr(min(ht(c) for c in C), 5))
