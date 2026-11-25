import sys
sys.argv = sys.argv[:1]
exec(open('pencil_tree.py').read().split("if __name__ == '__main__':")[0])
from mpmath import findpoly, nstr, sqrt
mp.dps = 400
U = random_22(1, 1); n = 4; s2 = mpf(2) ** (mpf(1) / 5)
lo, hi = s2 * mpf('0.7620257'), s2 * mpf('0.7620258')
P, nodes, halts, lbd, deepest, pc, op = explore(U, lo, hi, 60000)
d, l, h, k = deepest[0]; x = (l + h) / 2
print('depth', d, 'width', nstr(h - l, 5)); print('x* =', nstr(x, 60))
for deg in (2, 4, 8):
    print(deg, findpoly(x, deg, maxcoeff=10**6))
# run at x*: path data
psi = [sqrt(x) * P.lp[k] + P.lm[k] / sqrt(x) for k in range(n)]
C = [[int(i == j) for j in range(n)] for i in range(n)]
C = [[-t for t in v] if sum(v[k] * psi[k] for k in range(n)) < 0 else v for v in C]
for st in range(d + 5):
    r = P.step(C, x * (1 - mpf(10)**-300), x * (1 + mpf(10)**-300))
    if r[0] != 'move': print('step', st, r[:1], r[1] if r[0] == 'halt' else ''); break
    C = r[1]
    if st % 6 == 0 or st > d - 3:
        G = gram(C, U); hts = [sum(C[i][k] * psi[k] for k in range(n)) for i in range(n)]
        print(st, 'maxG', max(abs(G[a][b]) for a in range(n) for b in range(n)), 'maxC', max(abs(t) for v in C for t in v), 'h', [nstr(t, 4) for t in hts])
