import sys, re, glob, json, time
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
exec(open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/kerB_test.py').read().split('\nrng =')[0])
import core
from mpmath import mp, mpf
mp.dps = int(sys.argv[1]); CAP = int(sys.argv[2])
Us = set()
for f in glob.glob('/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination/ffh/*.log') + glob.glob('/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion/cand_*.txt'):
    for m in re.finditer(r'\[\[1,[\d\s,\-\[\]]*\]\]', open(f).read()):
        try: U = json.loads(m.group(0))
        except Exception: continue
        if all(len(r) == len(U) for r in U) and all(U[i][i] == 1 and all(U[i][j] == 0 for j in range(i)) for i in range(len(U))):
            Us.add(json.dumps(U))
print('distinct U:', len(Us), flush=True)
def check(C, U, bv):
    n = len(C); A = [[U[i][j]+U[j][i] for j in range(n)] for i in range(n)]
    h = [sum(C[i][k]*bv[k] for k in range(n)) for i in range(n)]
    G = [[sum(C[i][p]*A[p][q]*C[j][q] for p in range(n) for q in range(n)) for j in range(n)] for i in range(n)]
    pair = any(h[i]**2 + h[j]**2 - G[i][j]*h[i]*h[j] <= 0 for i in range(n) for j in range(i+1, n))
    tri = any(abs(G[i][j]) == 2 and abs(G[i][k]) == 2 and abs(G[j][k]) == 2 and G[i][j]*G[i][k]*G[j][k] == 8
              for i in range(n) for j in range(i+1, n) for k in range(j+1, n))
    return pair, tri
from collections import Counter; cnt = Counter(); t0 = time.time()
for Uj in sorted(Us, key=len):
    U = json.loads(Uj); n = len(U); s = mpf(2)**(mpf(1)/(2*(n+1)))
    try: bv, err = core.beacon_rel(U, s)
    except Exception as e: bv, err = None, 'exc'
    if err: cnt['beacon:' + str(err)] += 1; continue
    C = [[int(i == j) for j in range(n)] for i in range(n)]
    C = [[-x for x in v] if sum(v[k]*bv[k] for k in range(n)) < 0 else v for v in C]
    firstpair = firsttri = None; res = None
    for st in range(CAP):
        p, t = check(C, U, bv)
        if p and firstpair is None: firstpair = st
        if t and firsttri is None: firsttri = st
        nxt = first_found(C, bv, U)
        if nxt is None:
            G = mat(C, U); res = 'obtuse' if all(G[a][b] <= 0 for a in range(n) for b in range(a+1, n)) else 'stall'; break
        C = nxt
    if res is None: res = 'cap'
    key = res + (' pair' if firstpair is not None else '') + (' tri' if firsttri is not None else '')
    cnt[key] += 1
    if res == 'cap' or (res == 'obtuse' and (firstpair is not None or firsttri is not None)) or (st > 200):
        print(key, 'steps', st, 'pair@', firstpair, 'tri@', firsttri, Uj, flush=True)
print(dict(cnt), 'time %.0fs' % (time.time() - t0), flush=True)
