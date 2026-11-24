import sys, random, time, itertools, json
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent'); sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
exec(open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/kerB_test.py').read().split('\nrng =')[0])
import core, sympy
from mpmath import mp, mpf
from collections import Counter
mp.dps = 60
rng = random.Random(int(sys.argv[1])); TL = float(sys.argv[2]); t0 = time.time(); X = sympy.symbols('X')
st = Counter(); longest = []
while time.time() - t0 < TL:
    U = [[1 if i == j else (rng.randint(-4, 4) if j > i else 0) for j in range(4)] for i in range(4)]
    Um = sympy.Matrix(U); A = Um + Um.T
    ev = A.eigenvals(); sig = (sum(m for e, m in ev.items() if sympy.re(sympy.N(e)) > 0), sum(m for e, m in ev.items() if sympy.re(sympy.N(e)) < 0))
    if sig != (2, 2): st['sig'] += 1; continue
    c = -Um.inv() * Um.T; f = sympy.factor_list(c.charpoly(X).as_expr())
    if len(f[1]) != 1 or f[1][0][1] != 1: st['reducible(V!=0)'] += 1; continue
    s = mpf(2)**(mpf(1)/10); bv, err = core.beacon_rel(U, s)
    if err: st['beacon_' + err] += 1; continue
    n = 4; C = [[int(i == j) for j in range(n)] for i in range(n)]
    C = [[-x for x in v] if sum(v[k]*bv[k] for k in range(n)) < 0 else v for v in C]
    for step in range(3000):
        nxt = first_found(C, bv, U)
        if nxt is None: break
        C = nxt
    st['halt' if step < 2999 else 'CAP'] += 1
    longest.append((step, U))
print(dict(st), 'time %.0fs' % (time.time() - t0))
for L in sorted(longest, key=lambda x: -x[0])[:5]: print(L)
