"""E13: cost of the plateau search (BFS inside {M <= m}) as n grows, on M<=1 classes (type A_n and D_n, finite type) and on
random-walk inputs of affine/wild classes with small entries.  Reports visited nodes and YES path length.
usage: python3 e13_plateau.py"""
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


print('family    n   trials  visited(median,max)  pathlen(max)  sec(max)')
for fam in ('A', 'D', 'A~', 'E~', 'K+tail'):
    for n in (5, 6, 7, 8, 9, 10, 11, 12):
        vis = []; pl = []; secs = []
        for t in range(12):
            if fam == 'A':
                q0 = path_quiver(n); mcap = 1
            elif fam == 'D':
                q0 = path_quiver(n, [(n - 3, n - 1, 1), (n - 2, n - 1, 0)]); mcap = 1
            elif fam == 'A~':
                q0 = path_quiver(n, [(0, n - 1, 1)]); mcap = 1   # cycle, non-oriented (0->...->n-1 and 0->n-1)
            elif fam == 'E~':
                q0 = path_quiver(n, [(0, n - 1, 2)]); mcap = 2
            else:
                q0 = path_quiver(n, [(0, 1, 3)]); mcap = 3
            q = walk_M(q0, n, 4 * n, mcap)
            t0 = time.time()
            r = decide_comb(q, n, limit=2 * 10 ** 6, timeout=300)
            secs.append(time.time() - t0)
            if r['answer'] != 'YES':
                print('  !!', fam, n, q, r['answer'], r['reason']); continue
            vis.append(r['visited']); pl.append(len(r['path']))
        vis.sort()
        print('%-8s %3d %5d   %8d %9d   %6d   %8.2f' % (fam, n, len(vis), vis[len(vis) // 2], vis[-1], max(pl), max(secs)), flush=True)
