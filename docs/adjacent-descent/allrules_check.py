# usage: python3 allrules_check.py suspects 3000 | python3 allrules_check.py yes 3000
# all fast shadow rules on the stored suspects and on YES runs: Pair (state pairs), NullPair (archive), TS (state triples)
import sys, re, glob, json, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent'); sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
exec(open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/kerB_test.py').read().split('\nrng =')[0])
import core
from mpmath import mp, mpf
from collections import Counter
mp.dps = int(sys.argv[3]) if len(sys.argv) > 3 else 120; CAP = int(sys.argv[2])
def possig(M):
    tr = M[0][0]+M[1][1]+M[2][2]
    m2 = M[0][0]*M[1][1]-M[0][1]**2 + M[0][0]*M[2][2]-M[0][2]**2 + M[1][1]*M[2][2]-M[1][2]**2
    det = (M[0][0]*(M[1][1]*M[2][2]-M[1][2]**2) - M[0][1]*(M[0][1]*M[2][2]-M[1][2]*M[0][2]) + M[0][2]*(M[0][1]*M[1][2]-M[1][1]*M[0][2]))
    co = [c for c in [1, -tr, m2, -det] if c != 0]
    return sum(1 for a, b in zip(co, co[1:]) if a*b < 0)
def run(U):
    n = len(U); s = mpf(2)**(mpf(1)/(2*(n+1)))
    try: bv, err = core.beacon_rel(U, s)
    except Exception: return 'beacon exc', None
    if err: return 'beacon ' + err, None
    A0 = [[U[i][j]+U[j][i] for j in range(n)] for i in range(n)]
    Af = lambda x, y: sum(x[p]*A0[p][q]*y[q] for p in range(n) for q in range(n))
    ht = lambda v: sum(v[k]*bv[k] for k in range(n))
    C = [[int(i == j) for j in range(n)] for i in range(n)]; C = [[-x for x in v] if ht(v) < 0 else v for v in C]
    first = {}; deltas = set()
    for st in range(CAP):
        G = [[Af(C[i], C[j]) for j in range(n)] for i in range(n)]; h = [ht(c) for c in C]
        if 'pair' not in first and any(h[i]**2 + h[j]**2 - G[i][j]*h[i]*h[j] <= 0 for i in range(n) for j in range(i+1, n)): first['pair'] = st
        if 'ts' not in first and any(possig([[G[a][b] for b in T] for a in T]) <= 1 for T in itertools.combinations(range(n), 3)): first['ts'] = st
        if 'icc' not in first:
            zs = []
            for i in range(n):
                for j in range(i+1, n):
                    if G[i][j] <= -2: zs.append([C[i][k]+C[j][k] for k in range(n)])
                    elif G[i][j] == 2:
                        d = [C[i][k]-C[j][k] for k in range(n)]; zs.append([-t for t in d] if ht(d) < 0 else d)
            if any(Af(zs[a], zs[b]) > 0 for a in range(len(zs)) for b in range(a+1, len(zs))): first['icc'] = st
        if 'null' not in first:
            for i in range(n):
                for j in range(i+1, n):
                    if G[i][j] == 2:
                        d = [C[i][k]-C[j][k] for k in range(n)]; deltas.add(tuple(-t for t in d) if ht(d) < 0 else tuple(d))
            dl = list(deltas)
            if any(Af(dl[a], dl[b]) > 0 for a in range(len(dl)) for b in range(a+1, len(dl))): first['null'] = st
        nxt = first_found(C, bv, U)
        if nxt is None:
            Gm = mat(C, U); return ('obtuse' if all(Gm[a][b] <= 0 for a in range(n) for b in range(a+1, n)) else 'stall'), (st, first)
        C = nxt
    return 'cap', (CAP, first)
if sys.argv[1] == 'suspects':
    Us = set()
    for f in glob.glob('/home/bepis/math/quiver-mutation/docs/adjacent-descent/termination/ffh/*.log') + glob.glob('/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion/cand_*.txt'):
        for m in re.finditer(r'\[\[1,[\d\s,\-\[\]]*\]\]', open(f).read()):
            try: U = json.loads(m.group(0))
            except Exception: continue
            if all(len(r) == len(U) for r in U) and all(U[i][i] == 1 and all(U[i][j] == 0 for j in range(i)) for i in range(len(U))): Us.add(json.dumps(U))
    rows = [json.loads(u) for u in sorted(Us, key=len)]
elif sys.argv[1] == 'yeslong':
    rows = [json.loads(l)['U'] for l in open('/home/bepis/math/quiver-mutation/user-impl/dataset/data_long_clean.jsonl')]
else:
    rows = [json.loads(l)['U'] for l in open('/home/bepis/math/quiver-mutation/user-impl/dataset/data_200.jsonl')]
cnt = Counter(); worst = []
for U in rows:
    res, info = run(U)
    if info is None: cnt[res] += 1; continue
    st, first = info; anyf = min(first.values()) if first else None
    cnt[res + (' caught' if first else ' silent')] += 1
    if res == 'obtuse' and first: print('SOUNDNESS VIOLATION?', first, U)
    if st >= 300: worst.append((st, res, first))
print(dict(cnt))
for w in sorted(worst, key=lambda x: -x[0])[:20]: print(w)
