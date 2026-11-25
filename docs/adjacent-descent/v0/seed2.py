import sys
sys.argv = sys.argv[:1]
exec(open('pencil_tree.py').read().split("if __name__ == '__main__':")[0])
from mpmath import nstr, sqrt
mp.dps = 80
U = random_22(2, 1); n = 4; P = Pencil(U); print(U, float(P.rho))
for x in (mpf('0.4860625'), mpf('0.4863'), mpf('0.4866')):
    psi = [sqrt(x) * P.lp[k] + P.lm[k] / sqrt(x) for k in range(n)]
    C = [[int(i == j) for j in range(n)] for i in range(n)]
    C = [[-t for t in v] if sum(v[k] * psi[k] for k in range(n)) < 0 else v for v in C]
    print('x =', x)
    for st in range(20001):
        r = P.step(C, x * (1 - mpf(10)**-60), x * (1 + mpf(10)**-60))
        if r[0] != 'move': print('  halt', st, r); break
        C = r[1]
        if st in (10, 100, 1000, 3000, 10000, 20000):
            G = gram(C, U); hts = [sum(C[i][k] * psi[k] for k in range(n)) for i in range(n)]
            print('  ', st, 'L', nstr(sum(hts), 12), 'G', [G[a][b] for a in range(n) for b in range(a+1, n)], 'maxC', max(abs(t) for v in C for t in v))
