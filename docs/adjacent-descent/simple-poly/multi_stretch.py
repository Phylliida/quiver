"""Family 5 (adversarial): several affine stretches composed. Start from an acyclic Euler form V (wild quiver that
contains Kronecker pairs and/or an A2~ block), then apply r rounds of: a few random single braid moves, followed by
a power sigma_a^(+-K) on a pair whose Gram entry is +-2 (closed form: the 2-step braid matrix is fixed, so the
power is a fast matrix power). U' = W V W^T stays in the braid orbit of V. The quiver B' is read off from U' at the
identity order; its truth comes from the decider. usage: multi_stretch.py OUT.jsonl"""
import sys, json, random, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from accel_descent import matmul, matpow, gram_full, M
from braid_built import move_rows


def mk(n, arrows):
    B = [[0] * n for _ in range(n)]
    for x, y, m in arrows: B[x][y] = m; B[y][x] = -m
    return B


SEEDS = [
    ('K2-K2-v', mk(4, [(0, 1, 2), (1, 2, 2), (2, 3, 1)]), (0, 1, 2, 3)),
    ('K2-v-K2', mk(5, [(0, 1, 2), (1, 2, 1), (2, 3, 1), (3, 4, 2)]), (0, 1, 2, 3, 4)),
    ('K2-A2~', mk(5, [(0, 1, 2), (1, 2, 1), (2, 3, 1), (3, 4, 1), (2, 4, 1)]), (0, 1, 2, 3, 4)),
    ('K2-K3', mk(4, [(0, 1, 2), (1, 2, 1), (2, 3, 3)]), (0, 1, 2, 3)),
    ('K2x3', mk(6, [(0, 1, 2), (1, 2, 1), (2, 3, 2), (3, 4, 1), (4, 5, 2)]), (0, 1, 2, 3, 4, 5)),
]


def stretch(W, V, a, K, inv):
    """sigma_a^(2K) (forward or inverse) on positions (a,a+1) with |entry| 2, by a fast power of the 2-step matrix."""
    n = len(V); I = [[int(i == j) for j in range(n)] for i in range(n)]
    G0 = gram_full(W, V); X = move_rows(I, gram_full(W, V), a, inv)    # one step as a matrix on rows
    W1 = matmul(X, W); X2 = move_rows(I, gram_full(W1, V), a, inv); S = matmul(X2, X)
    W2 = matmul(S, W); G2 = gram_full(W2, V)
    assert [[G2[i][j] for j in (a, a + 1)] for i in (a, a + 1)] == [[G0[i][j] for j in (a, a + 1)] for i in (a, a + 1)]
    return matmul(matpow(S, K), W)


def gen(seed=11, rs=(1, 2, 3, 4, 6, 8), js=(4, 8, 16, 32), reps=2):
    rng = random.Random(seed)
    for name, B0, order in SEEDS:
        V = M.companion(B0, order); n = len(V)
        assert all(V[a][b] <= 0 for a in range(n) for b in range(a + 1, n))
        for r in rs:
            for j in js:
                for t in range(reps):
                    W = [[int(i == k) for k in range(n)] for i in range(n)]; log = []
                    for _ in range(r):
                        for _ in range(rng.randint(0, 3)):
                            a = rng.randrange(n - 1); W = move_rows(W, gram_full(W, V), a, rng.random() < 0.5); log.append(('m', a))
                        G = gram_full(W, V); cand = [a for a in range(n - 1) if abs(G[a][a + 1]) == 2]
                        if not cand: continue
                        a = rng.choice(cand); K = rng.randint(2 ** (j - 1), 2 ** j); inv = rng.random() < 0.5
                        W = stretch(W, V, a, K, inv); log.append(('S', a, K, inv))
                    U = gram_full(W, V)
                    assert all(U[x][y] == 0 for x in range(n) for y in range(x)) and all(U[x][x] == 1 for x in range(n))
                    B = [[0] * n for _ in range(n)]
                    for x in range(n):
                        for y in range(x + 1, n): B[x][y] = -U[x][y]; B[y][x] = U[x][y]
                    ns = sum(1 for e in log if e[0] == 'S')
                    yield dict(id='ms %s r=%d j=%d t=%d' % (name, r, j, t), family='multistretch', B=B, U=U, truth=None,
                               meta=dict(seed=name, r=r, j=j, stretches=ns, log=log, V=V))


if __name__ == '__main__':
    with open(sys.argv[1], 'w') as f:
        for ins in gen():
            ins['n'] = len(ins['B']); ins['X'] = max(abs(x).bit_length() for r in ins['B'] for x in r)
            f.write(json.dumps(ins) + '\n')
