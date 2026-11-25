# usage: python3 cone4x.py 'U_json' TIME MAXRUN prune|noprune|prune_pair   (exact double-description cones, rank 3 or 4)
# Exact cone-splitting DFS for a rank-k block (k = 3 or 4) with unknown psi: double description (extreme rays,
# big integers, algebraic adjacency test). Prunes TS and pure-integer ICC (exact); records Pair at the centroid.
import sys, itertools, json, time
sys.set_int_max_str_digits(0)
from math import gcd
from fractions import Fraction as Fr
U = json.loads(sys.argv[1]); k = len(U); W = int(sys.argv[5]) if len(sys.argv) > 5 else 12; TL = float(sys.argv[2]); MAXRUN = int(sys.argv[3]); PRUNE = sys.argv[4].startswith('prune'); PAIRP = sys.argv[4] == 'prune_pair'
A0 = [[U[i][j]+U[j][i] for j in range(k)] for i in range(k)]
def Af(x, y): return sum(x[p]*A0[p][q]*y[q] for p in range(k) for q in range(k) if A0[p][q])
def chi(x, y): return sum(x[p]*U[p][q]*y[q] for p in range(k) for q in range(k) if U[p][q])
def dot(a, b): return sum(a[i]*b[i] for i in range(k))
def red(v):
    g = 0
    for x in v: g = gcd(g, abs(x))
    return [x // g for x in v] if g > 1 else v
def rank(rows):
    M = [list(r) for r in rows]; rk = 0; cols = k
    for c in range(cols):
        piv = next((i for i in range(rk, len(M)) if M[i][c] != 0), None)
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]
        for i in range(len(M)):
            if i != rk and M[i][c] != 0:
                a, b = M[rk][c], M[i][c]
                M[i] = red([a*M[i][j] - b*M[rk][j] for j in range(cols)])
        rk += 1
        if rk == len(M): break
    return rk
def clip(rays, cons, newc):
    """rays: extreme rays of {x: c.x >= 0 for c in cons}; add constraint newc."""
    vals = [dot(newc, r) for r in rays]
    pos = [r for r, v in zip(rays, vals) if v > 0]; zer = [r for r, v in zip(rays, vals) if v == 0]; neg = [(r, v) for r, v in zip(rays, vals) if v < 0]
    if not neg: return rays
    out = pos + zer
    allc = cons
    for rp in pos:
        vp = dot(newc, rp); Zp = [c for c in allc if dot(c, rp) == 0]
        for rn, vn in neg:
            common = [c for c in Zp if dot(c, rn) == 0]
            if rank(common) >= k - 2:
                out.append(red([vp*rn[i] - vn*rp[i] for i in range(k)]))
    # dedupe
    seen = set(); res = []
    for r in out:
        t = tuple(r)
        if t not in seen: seen.add(t); res.append(r)
    return res
def full(rays): return len(rays) >= k and rank(rays) == k
def possig(M):
    tr = M[0][0]+M[1][1]+M[2][2]
    m2 = M[0][0]*M[1][1]-M[0][1]**2 + M[0][0]*M[2][2]-M[0][2]**2 + M[1][1]*M[2][2]-M[1][2]**2
    det = (M[0][0]*(M[1][1]*M[2][2]-M[1][2]**2) - M[0][1]*(M[0][1]*M[2][2]-M[1][2]*M[0][2]) + M[0][2]*(M[0][1]*M[1][2]-M[1][1]*M[0][2]))
    co = [c for c in [1, -tr, m2, -det] if c != 0]
    return sum(1 for a, b in zip(co, co[1:]) if a*b < 0)
def int_rules(C):
    if not PRUNE: return None
    G = [[Af(C[i], C[j]) for j in range(k)] for i in range(k)]
    if any(possig([[G[a][b] for b in T] for a in T]) <= 1 for T in itertools.combinations(range(k), 3)): return 'TS'
    zs = [[C[i][q]+C[j][q] for q in range(k)] for i in range(k) for j in range(i+1, k) if G[i][j] <= -2]
    if any(Af(zs[a], zs[b]) > 0 for a in range(len(zs)) for b in range(a+1, len(zs))): return 'ICC'
    return None
def branches(C):
    G = [[chi(C[a], C[b]) for b in range(k)] for a in range(k)]
    prec = [[False]*k for _ in range(k)]
    for a in reversed(range(k)):
        for b in range(a+1, k):
            prec[a][b] = G[a][b] != 0 or any(prec[a][r] and prec[r][b] for r in range(a+1, b))
    out = []; pre = []
    for a, b in itertools.combinations(range(k), 2):
        al = G[a][b]
        if al <= 0 or any(prec[a][r] and prec[r][b] for r in range(a+1, b)): continue
        L = [r for r in range(a+1, b) if prec[r][b]]; R = [r for r in range(a+1, b) if not prec[r][b]]
        order = list(range(a)) + L + [a, b] + R + list(range(b+1, k)); p = a + len(L)
        for moved, pivot in ((b, a), (a, b)):
            dec = [2*C[moved][q] - al*C[pivot][q] for q in range(k)]
            r = [C[moved][q] - al*C[pivot][q] for q in range(k)]
            for sg in (1, -1):
                v = [sg*t for t in r]; rows = [C[i] for i in order]
                rows[p], rows[p+1] = (v, C[a]) if moved == b else (C[b], v)
                out.append((pre + [dec, v], rows, (a, b, al)))
            pre = pre + [[-t for t in dec]]
    return out
t0 = time.time(); best = (0, None); nodes = 0; stack = []
for sg in itertools.product((1, -1), repeat=k):
    C0 = [[sg[i]*int(i == j) for j in range(k)] for i in range(k)]
    if int_rules(C0): continue
    stack.append((C0, [list(r) for r in C0], [list(r) for r in C0], [], 0, 0, {tuple(r): 0 for r in C0}, [C0]))
while stack and time.time() - t0 < TL:
    C, cons, rays, path, ph, run, births, sts = stack.pop(); nodes += 1; stp = len(path) + 1
    for bcons, newC, info in branches(C):
        cs = list(cons); rr = rays; ok = True
        for c in bcons:
            rr = clip(rr, cs, c); cs = cs + [c]
            if not full(rr): ok = False; break
        if not ok: continue
        if int_rules(newC): continue
        nb = {tuple(r): births.get(tuple(r), stp) for r in newC}
        if min(nb.values()) < stp - W: continue
        if PAIRP:
            cen = [sum(r[i] for r in rr) for i in range(k)]
            h = [dot(c, cen) for c in newC]
            if any(h[i]**2 + h[j]**2 - Af(newC[i], newC[j])*h[i]*h[j] <= 0 for i in range(k) for j in range(i+1, k)): continue
        nph = ph + (1 if path and path[-1][:2] != info[:2] else 0)
        nrun = run + 1 if path and path[-1][:2] == info[:2] else 1
        if nrun > MAXRUN: continue
        npath = path + [info]
        if nph > best[0]: best = (nph, (npath, rr, newC, sts + [newC]))
        stack.append((newC, cs, rr, npath, nph, nrun, nb, sts + [newC]))
print('U', U, 'prune' if PRUNE else 'noprune', 'nodes', nodes, 'exhausted' if not stack else 'timeout', 'max phases', best[0], 'steps', len(best[1][0]) if best[1] else 0, 'time %.0fs' % (time.time()-t0))
if best[1]:
    path, rr, C, sts = best[1]
    cen = [sum(r[i] for r in rr) for i in range(k)]
    pf = None; pfpairs = []
    for st, Cs in enumerate(sts):
        h = [dot(c, cen) for c in Cs]
        fire = [(i, j) for i in range(k) for j in range(i+1, k) if h[i]**2 + h[j]**2 - Af(Cs[i], Cs[j])*h[i]*h[j] <= 0]
        if fire and pf is None: pf = st; pfpairs = fire
    nfire = sum(1 for Cs in sts if any((lambda h: h[i]**2 + h[j]**2 - Af(Cs[i], Cs[j])*h[i]*h[j] <= 0)([dot(c, cen) for c in Cs]) for i in range(k) for j in range(i+1, k)))
    print(' Pair (exact, at centroid): first fires at state', pf, 'of', len(sts), 'pairs', pfpairs, '; fires on', nfire, 'states', flush=True)
    print(' best path: steps', len(path), 'phases', best[0], 'final log10 max entries', [len(str(max(abs(x) for x in r))) for r in C], flush=True)
    import collections
    print(' alphas (log10, last 20):', [len(str(x[2])) for x in path][-20:], flush=True)
    print(' pairs used (last 20):', [x[:2] for x in path][-20:], flush=True)
