# usage: python3 front_pattern.py SEED N CAP TIME_LIMIT_S   (float heights, random generic psi, front pattern G01=0, G02 in {1,2}, G12 != 0)
import random, sys, time, itertools
from collections import Counter
rng = random.Random(int(sys.argv[1])); N = int(sys.argv[2]); CAP = int(sys.argv[3]); TL = float(sys.argv[4])
def gram(C, U, n): 
    UC = [[sum(U[p][q]*C[b][q] for q in range(n)) for p in range(n)] for b in range(n)]
    return [[sum(C[a][p]*UC[b][p] for p in range(n)) for b in range(n)] for a in range(n)]
def step(C, U, psi, n):
    G = gram(C, U, n); ht = lambda v: sum(v[k]*psi[k] for k in range(n))
    prec = [[False]*n for _ in range(n)]
    for a in reversed(range(n)):
        for b in range(a+1, n):
            prec[a][b] = G[a][b] != 0 or any(prec[a][r] and prec[r][b] for r in range(a+1, b))
    for a, b in itertools.combinations(range(n), 2):
        al = G[a][b]
        if al <= 0 or any(prec[a][r] and prec[r][b] for r in range(a+1, b)): continue
        L = [r for r in range(a+1, b) if prec[r][b]]; R = [r for r in range(a+1, b) if not prec[r][b]]
        rows = [C[i] for i in list(range(a)) + L + [a, b] + R + list(range(b+1, n))]
        p = a + len(L)
        for moved, pivot in ((b, a), (a, b)):
            r = [C[moved][k] - al*C[pivot][k] for k in range(n)]
            h0, h1 = ht(C[moved]), ht(r)
            if abs(h1) < h0*(1 - 1e-9):
                v = [-x for x in r] if h1 < 0 else r
                rows[p], rows[p+1] = (v, C[a]) if moved == b else (C[b], v)
                return rows, (a, len(L), al, h0 - abs(h1)), G
    return None, None, G
def pairfire(C, G, psi, n):
    h = [sum(c[k]*psi[k] for k in range(n)) for c in C]
    return any(h[i]**2 + h[j]**2 - (G[i][j] + G[j][i])*h[i]*h[j] <= 0 for i in range(n) for j in range(i+1, n))
stats = Counter(); t0 = time.time(); best = []
for it in range(N):
    if time.time() - t0 > TL: break
    n = rng.choice([4, 5, 6])
    U = [[1 if i == j else (rng.randint(-3, 3) if j > i else 0) for j in range(n)] for i in range(n)]
    U[0][1] = 0; U[0][2] = rng.choice([1, 2]); U[1][2] = rng.choice([-3, -2, -1, 1, 2, 3])
    psi = [rng.uniform(0.2, 3.0) * rng.choice([1, -1]) for _ in range(n)]
    C = [[int(i == j) for j in range(n)] for i in range(n)]
    C = [[-x for x in v] if sum(v[k]*psi[k] for k in range(n)) < 0 else v for v in C]
    fronts = 0; firstfire = None; minh = 1e9; res = 'cap'; dec = []
    for st in range(CAP):
        nxt, info, G = step(C, U, psi, n)
        if firstfire is None and pairfire(C, G, psi, n): firstfire = st
        if nxt is None: res = 'halt'; break
        if info[0] == 0 and info[1] > 0: fronts += 1
        dec.append((info[2], info[3], info[1]))
        C = nxt; minh = min(minh, min(sum(c[k]*psi[k] for k in range(n)) for c in C))
    stats[res] += 1; stats['fronts>=3'] += fronts >= 3
    if res == 'cap':
        W = dec[-1000:]; ds = sorted(set(round(d[1], 9) for d in W)); als = Counter(d[0] for d in W); Lne = sum(1 for d in W if d[2] > 0)
        tot = sum(sum(c[k]*psi[k] for k in range(n)) for c in C)
        print('CAP n=%d minh=%.4g fire=%s alphas=%s distinct_decreases=%d (min %.3g max %.3g) Lne=%d total_height=%.4g est_steps_left=%.3g' % (n, minh, firstfire, dict(als), len(ds), ds[0], ds[-1], Lne, tot, tot/max(ds[0],1e-300)))
    if st > 200 or fronts >= 5: best.append((st, fronts, firstfire, round(minh, 6), res, U, [round(x, 4) for x in psi]))
print(dict(stats), 'instances', it, 'time %.0fs' % (time.time() - t0))

