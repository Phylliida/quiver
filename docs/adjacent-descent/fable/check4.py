import sys, json, time; sys.path.insert(0, '.')
from adjrun import *
from rules2 import *
rows = [json.loads(l) for l in open('/home/bepis/math/quiver-mutation/user-impl/dataset/data_200.jsonl')]
N = int(sys.argv[1]); cnt = {}; t0 = time.time(); fired = []
for idx, row in enumerate(rows[:N]):
    U = row['U']; n = len(U); mp.dps = 100
    try: bv, lp, lm, rho = beacon(U, default_s(n))
    except Exception as e: cnt['beacon_err'] = cnt.get('beacon_err', 0) + 1; continue
    A0 = [[U[i][j]+U[j][i] for j in range(n)] for i in range(n)]
    C = start_state(U, bv); first = {}; res = 'cap'
    for st in range(3000):
        G = gram(C, U); S = sym(G); h = [sum(C[i][k]*bv[k] for k in range(n)) for i in range(n)]
        if 'eig' not in first and rule_eig(C, U, h): first['eig'] = st
        if 'cox3' not in first and rule_cox3(C, U, S): first['cox3'] = st
        if 'ts' not in first and rule_ts(S): first['ts'] = st
        nxt = first_found(C, bv, U, G)
        if nxt is None:
            res = 'obtuse' if all(G[a][b] <= 0 for a in range(n) for b in range(a+1, n)) else 'stall'; break
        C = nxt[0]
    key = res + (' FIRED' if first else ' silent'); cnt[key] = cnt.get(key, 0) + 1
    if first: fired.append((idx, res, first, U))
print(cnt, 'time %.0fs' % (time.time()-t0))
for f in fired[:10]: print(f)
