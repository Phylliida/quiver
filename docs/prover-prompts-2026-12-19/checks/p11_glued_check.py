# Coordinator check (2026-12-20): rank-five glued example. H: 0->1, 2=>1, 3->0, 3=>4 with F = k0 - k1, G = k0 - k3
# (ambient: 0->x->1, 2=>1, 3->y->0, 3=>4, X = S_x, Y = S_y). Checks the rows from the ambient contraction, R, L and their
# regularity (rank 5 and rank 7), the candidate (1,4,2,4,2), and the smallest two-sign exceptional vectors.
import sys
import random
from itertools import product
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_nonsimple_regular_check import inv
from p11_sincere_regular_check import euler, cone
from p11_mixed_indep_check import dim_end


def main(maxtot=14):
    H = [(0, 1), (2, 1), (2, 1), (3, 0), (3, 4), (3, 4)]
    E = euler(5, H)
    chi = lambda a, b: sum(a[i] * E[i][j] * b[j] for i in range(5) for j in range(5))
    # ambient: x = 5, y = 6; rows F = chi(S_x, -), G = chi(-, S_y) on the perpendicular lattice
    A = [(0, 5), (5, 1), (2, 1), (2, 1), (3, 6), (6, 0), (3, 4), (3, 4)]
    EA = euler(7, A)
    F = lambda k: k[0] - k[1]
    G = lambda k: k[0] - k[3]
    Ei = inv(E)
    P = [Ei[i] for i in range(5)]
    I = [[Ei[r][i] for r in range(5)] for i in range(5)]
    R = [max(0, -F(p)) for p in P]
    L = [max(0, -G(q)) for q in I]
    print('R', R, 'L', L)
    assert R == [0, 1, 2, 0, 0] and L == [0, 0, 0, 1, 2]
    print('regular in H (rank 5):', cone(E, R), cone(E, L), ' in ambient (rank 7):', cone(EA, R + [0, 0]), cone(EA, L + [0, 0]))
    assert cone(E, R) and cone(E, L) and cone(EA, R + [0, 0]) and cone(EA, L + [0, 0])
    print('X, Y regular in ambient:', cone(EA, [0] * 5 + [1, 0]), cone(EA, [0] * 6 + [1]))
    rng = random.Random(5)
    k = (1, 4, 2, 4, 2)
    print('candidate', k, 'q', chi(k, k), 'F', F(k), 'G', G(k), 'End', dim_end(k, H, rng))
    assert chi(k, k) == 1 and F(k) < 0 and G(k) < 0 and dim_end(k, H, rng) == 1
    found = []
    for v in product(range(6), repeat=5):
        if 0 < sum(v) <= maxtot and F(v) < 0 and G(v) < 0 and chi(v, v) == 1:
            if dim_end(v, H, rng) == 1:
                found.append(v)
    found.sort(key=sum)
    print('two-sign exceptional vectors with entries <= 5, total <=', maxtot, ':', found)
    assert found and sum(found[0]) == 13
    print('OK')


if __name__ == '__main__':
    main()
