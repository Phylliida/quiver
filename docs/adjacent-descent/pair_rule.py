# usage: python3 pair_rule.py nc_on_loops.py loops   |   python3 pair_rule.py nc_on_loops.py yes 200 80
import sys, json
exec(open(sys.argv[1]).read().split("STEPS =")[0])
def Dmin(C, U, bv):
    n = len(C); A = [[U[i][j]+U[j][i] for j in range(n)] for i in range(n)]
    h = [sum(C[i][k]*bv[k] for k in range(n)) for i in range(n)]
    best = None
    for i in range(n):
        for j in range(i+1, n):
            a = sum(C[i][p]*A[p][q]*C[j][q] for p in range(n) for q in range(n))
            D = (h[i]**2 + h[j]**2 - a*h[i]*h[j]) / (h[i]*h[j])
            if best is None or D < best[0]: best = (D, i, j, a)
    return best
def go(U, steps, label):
    n = len(U); s = mpf(2)**(mpf(1)/(2*(n+1))); bv, err = core.beacon_rel(U, s)
    if err: return label, 'beacon err ' + err
    C = [[int(i == j) for j in range(n)] for i in range(n)]
    C = [[-x for x in v] if sum(v[k]*bv[k] for k in range(n)) < 0 else v for v in C]
    lo = None
    for st in range(steps):
        d = Dmin(C, U, bv)
        if lo is None or d[0] < lo[0]: lo = (d[0], st, d[1:])
        if d[0] <= 0: return label, 'FIRES at step %d pair %s alpha %d D/hh=%s' % (st, d[1:3], d[3], mp.nstr(d[0], 5))
        nxt = first_found(C, bv, U)
        if nxt is None:
            G = mat(C, U); ob = all(G[a][b] <= 0 for a in range(n) for b in range(a+1, n))
            return label, 'halted %s at %d; min D/hh=%s' % ('obtuse' if ob else 'stall', st, mp.nstr(lo[0], 5))
        C = nxt
    return label, 'no fire in %d steps; min D/hh=%s at step %d' % (steps, mp.nstr(lo[0], 5), lo[1])
mp.dps = int(sys.argv[4]) if len(sys.argv) > 4 else 300
mode = sys.argv[2]
if mode == 'loops':
    for name in ['D', "D'", "D''", 'E', 'U8', 'U10']: print(*go(EX[name], 300, name))
else:
    rows = [json.loads(l) for l in open('/home/bepis/math/quiver-mutation/user-impl/dataset/data_200.jsonl')][:int(sys.argv[3])]
    from collections import Counter; cnt = Counter()
    for r in rows:
        lab, res = go(r['U'], 2000, 'n=%d' % r['n'])
        cnt[res.split()[0] + (' ' + res.split()[1] if res.startswith('halted') else '')] += 1
        if 'FIRES' in res or 'no fire' in res: print(lab, res, r['U'])
    print(dict(cnt))
