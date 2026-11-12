"""E13b: plateau search order: BFS vs best-first (priority cyc_score = (#vertices on oriented cycles, #arcs in SCCs, W)).
Same generator as e13_plateau.py.  usage: python3 e13b_best.py"""
import random, time
from fk import *
from fdecide import decide_comb
rng = random.Random(3)


def path_quiver(n, extra=None):
    A = [[0] * n for _ in range(n)]
    for i in range(n - 1):
        A[i][i + 1] = 1; A[i + 1][i] = -1
    if extra:
        for (i, j, v) in extra:
            A[i][j] = v; A[j][i] = -v
    return from_mat(A)


def walk_M(q, n, L, mcap):
    last = None
    for _ in range(L):
        ks = [k for k in range(n) if k != last]
        rng.shuffle(ks)
        for k in ks:
            y = mutate(q, k, n)
            if M(y) <= mcap:
                q = y; last = k; break
    return q

print('family    n   visited BFS (med,max)   visited best-first (med,max)  pathlen best (max)')
for fam in ('A', 'D', 'A~', 'E~', 'K+tail'):
    for n in (6, 8, 10, 11, 12, 14, 16):
        vb = []; vh = []; pl = []
        for t in range(10):
            if fam == 'A': q0 = path_quiver(n); mcap = 1
            elif fam == 'D': q0 = path_quiver(n, [(n - 3, n - 1, 1), (n - 2, n - 1, 0)]); mcap = 1
            elif fam == 'A~': q0 = path_quiver(n, [(0, n - 1, 1)]); mcap = 1
            elif fam == 'E~': q0 = path_quiver(n, [(0, n - 1, 2)]); mcap = 2
            else: q0 = path_quiver(n, [(0, 1, 3)]); mcap = 3
            q = walk_M(q0, n, 4 * n, mcap)
            rh = decide_comb(q, n, limit=10 ** 6, timeout=120, order='best')
            vh.append(rh['visited']); pl.append(len(rh.get('path', [])))
            if n <= 11:
                rb = decide_comb(q, n, limit=10 ** 6, timeout=120)
                vb.append(rb['visited'])
            assert rh['answer'] == 'YES', (q, rh)
        vb.sort(); vh.sort()
        print('%-8s %3d   %8s %8s        %8d %8d      %4d' % (fam, n, vb[len(vb) // 2] if vb else '-', vb[-1] if vb else '-',
                                                     vh[len(vh) // 2], vh[-1], max(pl)), flush=True)
