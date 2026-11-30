"""Braid-built stretches (family 3b): U' = W V W^T with V an acyclic Euler form (affine block + wild part) and W the
K-th power of a braid window on the affine block whose Gram block recurs exactly (an AR-translation of the block).
So U' lies in the braid orbit of the acyclic form V by construction; the descent is run at U' (identity order) and
the two-test procedure on the quiver B' read off from U' (B'_ab = -U'_ab, a<b), whose truth comes from the decider.
usage: braid_built.py OUT.jsonl"""
import sys, json, random, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from accel_descent import matmul, matpow, gram_full, M


def euler(B, order):
    return M.companion(B, order)


def move_rows(W, G, a, inv):
    """raw braid move on rows a, a+1 (no sign normalisation): forward (x,y)->(y, x - <x,y> y),
    inverse (x,y)->(y - <x,y> x, x); <x,y> = G[a][a+1]."""
    al = G[a][a + 1]; x, y = W[a], W[a + 1]; W = [r[:] for r in W]
    if not inv: W[a], W[a + 1] = y, [p - al * q for p, q in zip(x, y)]
    else: W[a], W[a + 1] = [q - al * p for p, q in zip(x, y)], x
    return W


def find_window(V, block, inv, maxm=12):
    """word (s_1 ... s_{r-1})^m on the block positions with exactly recurring Gram block; returns (T, word)."""
    n = len(V); I = [[int(i == j) for j in range(n)] for i in range(n)]
    W = I; base = [[V[i][j] for j in block] for i in block]
    word = []
    for m in range(1, maxm + 1):
        for a in block[:-1]:
            G = gram_full(W, V); W = move_rows(W, G, a, inv); word.append(a)
        G = gram_full(W, V)
        if [[G[i][j] for j in block] for i in block] == base and W != I:
            return W, word
    return None, None


def seeds():
    out = []
    # A2~ (0->1->2, 0->2) then K3 wild part; block first
    def mk(n, arrows):
        B = [[0] * n for _ in range(n)]
        for x, y, m in arrows: B[x][y] = m; B[y][x] = -m
        return B
    out.append(('A2~|K3', mk(5, [(0, 1, 1), (1, 2, 1), (0, 2, 1), (2, 3, 1), (3, 4, 3)]), (0, 1, 2, 3, 4), [0, 1, 2]))
    out.append(('A2~|v2', mk(4, [(0, 1, 1), (1, 2, 1), (0, 2, 1), (2, 3, 2)]), (0, 1, 2, 3), [0, 1, 2]))
    out.append(('A2~|v3', mk(4, [(0, 1, 1), (1, 2, 1), (0, 2, 1), (1, 3, 3)]), (0, 1, 2, 3), [0, 1, 2]))
    # block last: wild part first
    out.append(('K3|A2~', mk(5, [(2, 3, 1), (3, 4, 1), (2, 4, 1), (0, 1, 3), (1, 2, 1)]), (0, 1, 2, 3, 4), [2, 3, 4]))
    # A3~ (4-cycle, non-oriented: 0->1->2->3, 0->3) + wild vertex
    out.append(('A3~|v2', mk(5, [(0, 1, 1), (1, 2, 1), (2, 3, 1), (0, 3, 1), (3, 4, 2)]), (0, 1, 2, 3, 4), [0, 1, 2, 3]))
    # D4~ leaves 1..4 -> centre 0, then vertex 5 (4->5 double): order leaves, centre, 5
    out.append(('D4~|v2', mk(6, [(1, 0, 1), (2, 0, 1), (3, 0, 1), (4, 0, 1), (0, 5, 2)]), (1, 2, 3, 4, 0, 5), [0, 1, 2, 3, 4]))
    # two affine blocks: A2~ + Kronecker(2) linked by a wild arrow
    out.append(('A2~|A1~', mk(5, [(0, 1, 1), (1, 2, 1), (0, 2, 1), (2, 3, 1), (3, 4, 2)]), (0, 1, 2, 3, 4), [0, 1, 2]))
    return out


def gen(js=(1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 60), mixes=(0, 2, 6), seed=5):
    rng = random.Random(seed)
    for name, B0, order, block in seeds():
        V = euler(B0, order); n = len(V)
        assert all(V[a][b] <= 0 for a in range(n) for b in range(a + 1, n))
        bpos = [order.index(v) for v in block] if False else list(range(min(order.index(v) for v in block), min(order.index(v) for v in block) + len(block)))
        for inv in (False, True):
            T, word = find_window(V, bpos, inv)
            if T is None: print('no window', name, inv); continue
            for j in js:
                K = 2 ** j; W = matpow(T, K); U1 = gram_full(W, V)
                for mix in mixes:
                    U = U1; Wm = W
                    for _ in range(mix):                    # a few random braid moves anywhere (still in the orbit)
                        a = rng.randrange(n - 1); Wm = move_rows(Wm, gram_full(Wm, V), a, rng.random() < 0.5)
                    U = gram_full(Wm, V)
                    assert all(U[a][b] == 0 for a in range(n) for b in range(a)) and all(U[a][a] == 1 for a in range(n))
                    B = [[0] * n for _ in range(n)]
                    for a in range(n):
                        for b in range(a + 1, n): B[a][b] = -U[a][b]; B[b][a] = U[a][b]
                    yield dict(id='bb %s inv=%d j=%d mix=%d' % (name, inv, j, mix), family='braidbuilt', B=B, U=U,
                               truth=None, meta=dict(seed=name, inv=inv, j=j, K=K, mix=mix, window=word, V=V))


if __name__ == '__main__':
    with open(sys.argv[1], 'w') as f:
        for ins in gen():
            ins['n'] = len(ins['B']); ins['X'] = max(abs(x).bit_length() for r in ins['B'] for x in r)
            f.write(json.dumps(ins) + '\n')
