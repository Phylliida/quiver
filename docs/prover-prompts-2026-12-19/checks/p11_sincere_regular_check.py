# Coordinator check (2026-12-20): the (--) core as H itself. H: 0->1, 2=>1, 0->4, 3->4, 3=>5 with F = k0 - k1,
# G = k4 - k3 (ambient: 0->x->1, 2=>1, 0->4, 3->y->4, 3=>5, X = S_x, Y = S_y). Checks R, L dimension vectors and that
# their classes stay positive under tau^{+-k} in H (rank 6) and in the ambient quiver (rank 8).
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_nonsimple_regular_check import inv, mul


def euler(n, arrows):
    E = [[int(i == j) for j in range(n)] for i in range(n)]
    for t, h in arrows:
        E[t][h] -= 1
    return E


def cone(E, v, steps=30):
    n = len(E)
    ET = [list(r) for r in zip(*E)]
    Phi = [[-x for x in row] for row in mul(inv(E), ET)]
    Phinv = [[-x for x in row] for row in mul(inv(ET), E)]
    for M in (Phi, Phinv):
        w = v[:]
        for _ in range(steps):
            w = [sum(M[i][j] * w[j] for j in range(n)) for i in range(n)]
            if min(w) < 0 or max(w) == 0:
                return False
    return True


def main():
    H = [(0, 1), (2, 1), (2, 1), (0, 4), (3, 4), (3, 5), (3, 5)]
    E = euler(6, H)
    Ei = inv(E)
    F = lambda x: x[0] - x[1]
    G = lambda x: x[4] - x[3]
    P = [Ei[i] for i in range(6)]
    I = [[Ei[r][i] for r in range(6)] for i in range(6)]
    R = [max(0, -F(p)) for p in P]
    L = [max(0, -G(q)) for q in I]
    print('R', R, 'L', L)
    assert R == [0, 1, 2, 0, 0, 0] and L == [0, 0, 0, 1, 0, 2]
    print('H (rank 6): R regular class', cone(E, R), ' L regular class', cone(E, L))
    # ambient: vertices 0..5 as before, x = 6, y = 7
    A = [(0, 6), (6, 1), (2, 1), (2, 1), (0, 4), (3, 7), (7, 4), (3, 5), (3, 5)]
    EA = euler(8, A)
    print('ambient (rank 8): R regular class', cone(EA, R + [0, 0]), ' L regular class', cone(EA, L + [0, 0]))
    assert cone(E, R) and cone(E, L) and cone(EA, R + [0, 0]) and cone(EA, L + [0, 0])
    print('OK')


if __name__ == '__main__':
    main()
