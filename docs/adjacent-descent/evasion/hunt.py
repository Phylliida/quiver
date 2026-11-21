"""Broad hunt for long / precision-dependent first-found runs, recording the detector (rank-1 triple),
R1 and zero-height status of every flagged run.
usage: hunt.py family n count seed W [svals]
families: rand (random U), sig (random U with >= 2 positive and >= 2 negative eigenvalues of A),
          walk (random mutation walk of a random B, random order), even (A off-diagonal even: entries in
          {0,+-2,+-4}), lor3 (front 3-block Lorentzian with |entries| <= 3, rest random)
Per U: beacon at dps 300 once; runs at D = 60 and 120 (cap CAP); if they differ or hit the cap: D = 240.
Prints FLAG lines; final tally. dimV computed exactly (sympy) only for flagged U."""
import sys, random, time, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import core
from mpmath import mp, mpf
fam, n, count, seed, W = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
svals = sys.argv[6].split(',') if len(sys.argv) > 6 else ['alg']
CAP = 3000
rng = random.Random(seed)

def randU():
    U = [[int(i == j) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if fam == 'even': U[i][j] = 2 * rng.randint(-W, W)
            else: U[i][j] = rng.randint(-W, W)
    return U

def mutate(B, k):
    m = len(B); C = [row[:] for row in B]
    for i in range(m):
        for j in range(m):
            if i == k or j == k: C[i][j] = -B[i][j]
            else: C[i][j] = B[i][j] + (abs(B[i][k]) * B[k][j] + B[i][k] * abs(B[k][j])) // 2
    return C

def gen():
    if fam in ('rand', 'sig', 'even'):
        U = randU()
        if fam == 'sig':
            p, q, z = core.sig_int([[U[i][j] + U[j][i] for j in range(n)] for i in range(n)])
            if p < 2 or q < 2: return None
        return U
    if fam == 'walk':
        B = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n): x = rng.randint(-W, W); B[i][j] = x; B[j][i] = -x
        for _ in range(rng.randint(1, 6)): B = mutate(B, rng.randrange(n))
        if max(abs(x) for r in B for x in r) > 30: return None
        order = list(range(n)); rng.shuffle(order)
        return core.companion(B, order)
    if fam == 'lor3':
        U = randU()
        while True:
            a, b, c = [rng.randint(-3, 3) for _ in range(3)]
            m = a * a + b * b + c * c - a * b * c - 2
            if m > 2 and (a, b, c) != (0, 0, 0): break
        U[0][1], U[0][2], U[1][2] = a, b, c
        return U

def connected(U):
    seen = {0}; st = [0]
    while st:
        i = st.pop()
        for j in range(n):
            if j not in seen and (U[min(i, j)][max(i, j)] != 0): seen.add(j); st.append(j)
    return len(seen) == n

tally = {}; t0 = time.time()
def bump(k): tally[k] = tally.get(k, 0) + 1
for t in range(count):
    U = gen()
    if U is None or not connected(U): bump('skip'); continue
    psi300 = {}
    for s in svals:
        p, err = core.psi_float(U, s, 300)
        if p is None: bump('noeig'); break
        psi300[s] = p
    else:
        for s in svals:
            res = []
            for D in (60, 120):
                psi, _ = core.psi_fixed(U, s, D, psi=psi300[s])
                res.append((D, core.run(U, psi, D, cap=CAP)))
            st = [(i['status'], i['steps']) for _, i in res]
            if st[0] == st[1] and st[0][0] != 'cap':
                bump('halt'); continue
            psi, _ = core.psi_fixed(U, s, 240, psi=psi300[s])
            res.append((240, core.run(U, psi, 240, cap=CAP, tail=8)))
            st = [(i['status'], i['steps']) for _, i in res]
            v = 'CAP' if all(x[0] == 'cap' for x in st) else 'DIFF'
            trip = any(i['triple'] for _, i in res); zero = any(i['zero'] is not None for _, i in res)
            r1 = any(i['R1'] for _, i in res)
            key = v + ('/tri' if trip else '') + ('/zero' if zero else '') + ('/R1' if r1 else '')
            bump(key)
            try:
                vd = core.vdata(U); dv = vd.get('dimV'); kb = vd.get('dimkerB')
            except Exception as e:
                dv = '?'; kb = '?'
            print('FLAG', key, 'dimV=%s kerB=%s' % (dv, kb), 's=' + s, U, core.summarize(res, v),
                  'last', res[-1][1]['moves'], flush=True)
    if t % 200 == 0:
        print('progress', t, tally, '%.0fs' % (time.time() - t0), flush=True)
print('SUMMARY', fam, n, W, tally, '%.0fs' % (time.time() - t0), flush=True)
