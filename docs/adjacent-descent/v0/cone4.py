# usage: python3 cone4.py 'U_json' SEED TIME MAXRUN [noprune]   (rank-k block, hit-and-run sampled cones)
# Cone-splitting DFS for a rank-k block (k=4) with unknown functional psi, via hit-and-run samples.
# Prunes states where TS or pure-integer ICC fires, and keeps only samples where Pair is silent.
import sys, itertools, random, time, json
from mpmath import mp, mpf, sqrt
mp.dps = 50
rng = random.Random(int(sys.argv[2])); U = json.loads(sys.argv[1]); k = len(U); TL = float(sys.argv[3]); MAXRUN = int(sys.argv[4])
NS = 24
PRUNE = not (len(sys.argv) > 5 and sys.argv[5] == 'noprune')
A0 = [[U[i][j]+U[j][i] for j in range(k)] for i in range(k)]
def Af(x, y): return sum(x[p]*A0[p][q]*y[q] for p in range(k) for q in range(k) if A0[p][q])
def chi(x, y): return sum(x[p]*U[p][q]*y[q] for p in range(k) for q in range(k) if U[p][q])
def dot(c, p): return sum(c[i]*p[i] for i in range(k))
def nrm(p): m = max(abs(x) for x in p); return [x/m for x in p]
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
def pair_silent(C, p):
    if not PRUNE: return True
    h = [dot(c, p) for c in C]
    return all(h[i]**2 + h[j]**2 - Af(C[i], C[j])*h[i]*h[j] > 0 for i in range(k) for j in range(i+1, k))
def hitrun(p, cons, steps=6):
    for _ in range(steps):
        d = [mpf(rng.gauss(0, 1)) for _ in range(k)]
        lo, hi = mpf(-10)**0, mpf(1)   # search t in (lo, hi) keeping all cons > 0
        lo, hi = mpf(-1), mpf(1)
        for c in cons:
            a, b = dot(c, p), dot(c, d)
            if b > 0: lo = max(lo, -a/b)
            elif b < 0: hi = min(hi, -a/b)
        if lo >= hi: continue
        t = lo + (hi - lo)*mpf(rng.random())
        q = [p[i] + t*d[i] for i in range(k)]
        if all(dot(c, q) > 0 for c in cons): p = nrm(q)
    return p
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
    cons = [list(r) for r in C0]
    samp = [nrm([mpf(sg[i])*mpf(rng.random() + 0.01) for i in range(k)]) for _ in range(NS)]
    if int_rules(C0): continue
    samp = [p for p in samp if pair_silent(C0, p)]
    if samp: stack.append((C0, cons, samp, [], 0, 0))
while stack and time.time() - t0 < TL:
    C, cons, samp, path, ph, run = stack.pop(); nodes += 1
    for bcons, newC, info in branches(C):
        cs = cons + bcons
        ok = [p for p in samp if all(dot(c, p) > 0 for c in bcons)]
        if not ok:
            # try to find interior points of the child cone by hit-and-run inside the parent cone
            for p in samp[:6]:
                q = hitrun(p, cons, 8)
                if all(dot(c, q) > 0 for c in bcons): ok.append(q)
            if not ok: continue
        if int_rules(newC): continue
        ok = [p for p in ok if pair_silent(newC, p)]
        if not ok: continue
        ok = [hitrun(p, cs, 3) for p in ok]
        while len(ok) < NS // 2: ok.append(hitrun(ok[rng.randrange(len(ok))], cs, 4))
        nph = ph + (1 if path and path[-1][:2] != info[:2] else 0)
        nrun = run + 1 if path and path[-1][:2] == info[:2] else 1
        if nrun > MAXRUN: continue
        npath = path + [info]
        if nph > best[0]: best = (nph, (npath, ok[0], newC))
        stack.append((newC, cs, ok, npath, nph, nrun))
print('U', U, 'nodes', nodes, 'max phases', best[0], 'steps', len(best[1][0]) if best[1] else 0, 'time %.0fs' % (time.time()-t0))
if best[1]:
    path, p, C = best[1]
    print(' psi ~', [mp.nstr(x, 10) for x in p]); print(' alphas', [x[2] for x in path][-14:])
    print(' max entry', max(abs(x) for r in C for x in r), ' min height', mp.nstr(min(dot(c, p) for c in C), 4))
    # rational near-kernel check: min |psi(v)| over small integer v
    best_v = min(((abs(dot(v, p)), v) for v in itertools.product(range(-3, 4), repeat=k) if any(v)), key=lambda x: x[0])
    print(' min |psi(v)| over |v_i|<=3:', mp.nstr(best_v[0], 4), best_v[1])
