# Coordinator check (2026-12-20): the sandwich example. H = 0=>1=>2=>3 (double arrows) plus three arrows 0->3,
# F = 2k_0 - k_1, G = 2k_3 - k_2. Checks R = S_1, L = S_2, regularity, chi(S_i, tau^2 S_i), the sign claims along
# the tau-orbits of S_1 and S_2, and the minimal solutions (0,1,2,0), (0,2,1,0).
import sys
import random
from itertools import product
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_nonsimple_regular_check import inv, mul
from p11_mixed_indep_check import dim_end


def main():
    n = 4
    arrows = [(0, 1), (0, 1), (1, 2), (1, 2), (2, 3), (2, 3), (0, 3), (0, 3), (0, 3)]
    E = [[int(i == j) for j in range(n)] for i in range(n)]
    for t, h in arrows:
        E[t][h] -= 1
    chi = lambda x, y: sum(x[i] * E[i][j] * y[j] for i in range(n) for j in range(n))
    F = lambda x: 2 * x[0] - x[1]
    G = lambda x: 2 * x[3] - x[2]
    Ei = inv(E)
    P = [Ei[i] for i in range(n)]                       # P_i = row i (paths from i)
    I = [[Ei[r][i] for r in range(n)] for i in range(n)]  # I_i = column i (paths to i)
    R = [max(0, -F(p)) for p in P]
    L = [max(0, -G(q)) for q in I]
    print('P', P, 'I', I, 'R dims', R, 'L dims', L)
    assert R == [0, 1, 0, 0] and L == [0, 0, 1, 0]
    ET = [list(r) for r in zip(*E)]
    Phi = [[-x for x in row] for row in mul(Ei, ET)]
    Phinv = [[-x for x in row] for row in mul(inv(ET), E)]
    ap = lambda M, v: [sum(M[i][j] * v[j] for j in range(n)) for i in range(n)]
    for name, s in (('S1', [0, 1, 0, 0]), ('S2', [0, 0, 1, 0])):
        t2 = ap(Phi, ap(Phi, s))
        print(name, 'chi(S, tau^2 S) =', chi(s, t2))
        assert chi(s, t2) == 9
        fwd, bwd = s[:], s[:]
        for k in range(1, 25):
            fwd, bwd = ap(Phi, fwd), ap(Phinv, bwd)
            assert min(fwd) >= 0 and min(bwd) >= 0 and max(fwd) > 0 and max(bwd) > 0
            assert F(fwd) >= 0, (name, k, fwd)        # tau-positive translates: F >= 0
            assert G(bwd) >= 0, (name, -k, bwd)       # tau-negative translates: G >= 0
        print(name, 'regular; F >= 0 on tau^k, G >= 0 on tau^-k, k = 1..24; mouth', 'F', F(s), 'G', G(s))
    rng = random.Random(3)
    sols = []
    for k in product(range(4), repeat=4):
        if sum(k) <= 3 and F(k) < 0 and G(k) < 0 and chi(list(k), list(k)) == 1 and dim_end(k, arrows, rng) == 1:
            sols.append(k)
    print('two-sign exceptional vectors of total dimension <= 3:', sols)
    assert sorted(sols) == [(0, 1, 2, 0), (0, 2, 1, 0)]
    print('OK')


if __name__ == '__main__':
    main()


def extra():
    # chi(v, Psi^2 v) = 9a^2 + 34ab + 9b^2 for v = (0,a,b,0); (Psi v)_0 = 6a + 18b; the classes (0,j,j+1,0), (0,j+1,j,0)
    n = 4
    arrows = [(0, 1), (0, 1), (1, 2), (1, 2), (2, 3), (2, 3), (0, 3), (0, 3), (0, 3)]
    E = [[int(i == j) for j in range(n)] for i in range(n)]
    for t, h in arrows:
        E[t][h] -= 1
    chi = lambda x, y: sum(x[i] * E[i][j] * y[j] for i in range(n) for j in range(n))
    ET = [list(r) for r in zip(*E)]
    Psi = [[-x for x in row] for row in mul(inv(E), ET)]
    ap = lambda v: [sum(Psi[i][j] * v[j] for j in range(n)) for i in range(n)]
    for a in range(0, 7):
        for b in range(0, 7):
            v = [0, a, b, 0]
            assert chi(v, ap(ap(v))) == 9 * a * a + 34 * a * b + 9 * b * b
            assert ap(v)[0] == 6 * a + 18 * b
    for j in range(1, 8):
        for v in ([0, j, j + 1, 0], [0, j + 1, j, 0]):
            assert chi(v, v) == 1 and 2 * v[0] - v[1] < 0 and 2 * v[3] - v[2] < 0
            assert chi(v, ap(ap(v))) == 52 * j * j + 52 * j + 9
    print('extra: pairing formula, (Psi v)_0 = 6a+18b, and the family (0,j,j+1,0)/(0,j+1,j,0) for j <= 7: OK')


if __name__ == '__main__':
    extra()
