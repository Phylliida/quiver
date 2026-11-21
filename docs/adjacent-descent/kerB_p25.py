"""Search kernel-vector Markov candidates (v=(1,1,1,0..) in ker B) whose beacon gives the Prop 2.5 sign
pattern psi(e0)>0>psi(e1),psi(e2) (normalized block Gram (+2,-2,-2)), then run the first-found rule."""
import sys, itertools, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent')
import user_v2_sim as S
from mpmath import mp, mpf, nstr
exec(open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/kerB_test.py').read().split('rng = random.Random')[0])
n, seed, trials = map(int, sys.argv[1:4]); rng = random.Random(seed); tally = {}
svals = [('alg', lambda n: mpf(2)**(mpf(1)/(2*(n+1)))), ('1.12', lambda n: mpf('1.12')), ('0.77', lambda n: mpf('0.77')), ('1.61', lambda n: mpf('1.61'))]
for t in range(trials):
    B = [[0]*n for _ in range(n)]
    B[0][1], B[1][2], B[2][0] = 2, 2, 2
    for i in range(3, n):
        x, y = rng.randint(-5, 5), rng.randint(-5, 5); B[i][0], B[i][1], B[i][2] = x, y, -x - y
        for j in range(3, i): B[i][j] = rng.randint(-5, 5)
    for i in range(n):
        for j in range(n):
            if B[i][j] != 0: B[j][i] = -B[i][j]
    U = S.companion(B, list(range(n)))
    for name, sf in svals:
        mp.dps = 50; s = sf(n)
        bv, err = S.beacon(U, s)
        if err: tally['err'] = tally.get('err', 0) + 1; continue
        sg = tuple(1 if sum(bv[k]*(1 if k == i else 0) for k in range(n)) > 0 else -1 for i in range(3))
        p25 = sg in ((1, -1, -1), (-1, 1, 1))
        if not p25: tally['other pattern'] = tally.get('other pattern', 0) + 1; continue
        r50 = run(U, s, 4000); mp.dps = 100; bv2, _ = S.beacon(U, sf(n)); r100 = run(U, sf(n), 4000)
        key = ('P25', r50[0] if isinstance(r50, tuple) else r50, 'same' if r50 == r100 else 'DIFF')
        tally[key] = tally.get(key, 0) + 1
        if r50 != r100 or (isinstance(r50, tuple) and r50[0] == 'cap'):
            print('SUSPECT', B, name, r50, r100, flush=True)
print(tally, flush=True)
