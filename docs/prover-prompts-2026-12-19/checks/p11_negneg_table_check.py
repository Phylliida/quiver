# Coordinator check (2026-12-20): Schofield table, patterns, split and signed end roots of the (--) minimum.
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end
import random


def main():
    rng = random.Random(9)
    arrows = [(0, 1), (2, 1), (2, 1), (0, 4), (3, 4), (3, 5), (3, 5)]
    n = 6
    E = [[int(i == j) for j in range(n)] for i in range(n)]
    for t, h in arrows:
        E[t][h] -= 1
    chi = lambda x, y: sum(x[i] * E[i][j] * y[j] for i in range(n) for j in range(n))
    F = lambda x: x[0] - x[1]
    G = lambda x: x[4] - x[3]
    k = (1, 4, 2, 4, 1, 2)
    A, B = -F(k), -G(k)
    rows = [((1, 0, 0, 4, 1, 2), (0, 2, 1, 0, 0, 0), 1, 2, 6),
            ((0, 3, 2, 0, 0, 0), (1, 1, 0, 4, 1, 2), 1, 1, -9),
            ((1, 4, 2, 0, 0, 0), (0, 0, 0, 4, 1, 2), 1, 1, -9),
            ((1, 4, 2, 1, 1, 0), (0, 0, 0, 3, 0, 2), 1, 1, -9),
            ((0, 0, 0, 2, 0, 1), (1, 4, 2, 0, 1, 0), 2, 1, 6)]
    Bs, Cs = [], []
    for h, (U, V, a, b, delta) in enumerate(rows, 1):
        m = -chi(U, V)
        assert tuple(a * u + b * v for u, v in zip(U, V)) == k
        assert chi(U, U) == chi(V, V) == 1 and chi(V, U) == 0
        assert dim_end(U, arrows, rng) == 1 and dim_end(V, arrows, rng) == 1
        assert a * a + b * b - m * a * b == 1
        Bh = tuple((m * a - b) * u + a * v for u, v in zip(U, V))
        Ch = tuple(b * u + (m * b - a) * v for u, v in zip(U, V))
        assert tuple(m * x - y for x, y in zip(k, Bh)) == Ch
        d = A * G(Bh) - B * F(Bh)
        assert d == delta, (h, d, delta)
        Bs.append(Bh); Cs.append(Ch)
        print(h, 'm', m, 'B', Bh, 'C', Ch, 'Delta', d, 'F(C)', F(Ch), 'G(B)', G(Bh))
    assert F(Cs[0]) == -4 and G(Bs[4]) == -4 and G(Bs[0]) == 0 and F(Cs[4]) == 0
    assert Bs[0] == rows[0][1] and Cs[4] == rows[4][0]
    Z0, Zt = rows[1][0], rows[3][1]
    c0, ct = chi(Bs[0], Z0), chi(Zt, Cs[4])
    Zh0 = tuple(z - c0 * s for z, s in zip(Z0, Bs[0]))
    Zht = tuple(z - ct * s for z, s in zip(Zt, Cs[4]))
    print('chi(B1,Z0)', c0, 'chi(Zt,C5)', ct, 'Zhat0', Zh0, 'Zhatt', Zht)
    assert Zh0 == (0, -1, 0, 0, 0, 0) and Zht == (0, 0, 0, -1, 0, 0)
    print('OK')


if __name__ == '__main__':
    main()
