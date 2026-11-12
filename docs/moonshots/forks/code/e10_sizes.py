"""E10: size of the (labelled) forkless part of mutation-acyclic classes as n and the weights grow.
Families of acyclic seeds (vertex order 0<1<...<n-1, b_ij >= 0, value w unless overridden):
  abund      all w                                   (Ervin Lemma 2.15: exactly n non-forks)
  key0/key1  b_01 = 0 / 1 (0,1 twins: a key)          (Ervin Cor 5.3: pre-forkless part 4(n-2) / 10(n-2))
  far0/far1  b_02 = 0 / 1 (not twins)
  kron       b_01 = 2
  two0       b_01 = b_23 = 0
  path0      b_0j = 0 for j >= 2 (vertex 0 hangs on 1 only)
For each: BFS of the forkless part (node limit), finite?, size, #acyclic, max distance (inside the forkless part) from a
non-fork to the nearest acyclic quiver (multi-source BFS), and sublevel counts #{non-forks with M <= L} for L = w, 2w, 4w, 8w.
usage: python3 e10_sizes.py n_list w_list limit nproc out.jsonl"""
import sys, json
from collections import deque
from multiprocessing import Pool
from fk import *


def seed(n, w, fam):
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            A[i][j] = w; A[j][i] = -w
    def setv(i, j, v):
        A[i][j] = v; A[j][i] = -v
    if fam == 'key0': setv(0, 1, 0)
    if fam == 'key1': setv(0, 1, 1)
    if fam == 'far0': setv(0, 2, 0)
    if fam == 'far1': setv(0, 2, 1)
    if fam == 'kron': setv(0, 1, 2)
    if fam == 'two0': setv(0, 1, 0); setv(2, 3, 0)
    if fam == 'path0':
        for j in range(2, n): setv(0, j, 0)
    return from_mat(A)


def work(args):
    n, w, fam, limit = args
    q0 = seed(n, w, fam)
    seen, finite, nfe, over = forkless_bfs(q0, n, cap=None, limit=limit)
    nodes = list(seen)
    acyc = [x for x in nodes if is_acyclic(x, n)]
    dist = {x: 0 for x in acyc}
    dq = deque(acyc)
    while dq:
        x = dq.popleft()
        for k in range(n):
            y = mutate(x, k, n)
            if y in seen and y not in dist:
                dist[y] = dist[x] + 1; dq.append(y)
    # only trust distances of nodes whose whole ball is inside the explored set when infinite: report max over all anyway
    sub = {L: sum(1 for x in nodes if M(x) <= L) for L in (w, 2 * w, 4 * w, 8 * w)}
    return dict(n=n, w=w, fam=fam, q0=q0, finite=finite, size=len(nodes), nacyc=len(acyc),
                maxdist=max(dist.values()) if dist else None, sub=sub)


def main():
    ns = [int(x) for x in sys.argv[1].split(',')]
    ws = [int(x) for x in sys.argv[2].split(',')]
    limit, nproc, out = int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    fams = ['abund', 'key0', 'key1', 'far0', 'far1', 'kron', 'two0', 'path0']
    jobs = [(n, w, f, limit) for n in ns for f in fams for w in ws if not (f == 'two0' and n < 4)]
    with Pool(nproc) as P, open(out, 'w') as g:
        for r in P.imap(work, jobs):
            g.write(json.dumps(r) + '\n'); g.flush()
            print('n=%d %-6s w=%d finite=%-5s size=%-7d acyc=%-5d maxdist=%s sub=%s' % (
                r['n'], r['fam'], r['w'], r['finite'], r['size'], r['nacyc'], r['maxdist'], r['sub']), flush=True)


if __name__ == '__main__':
    main()
