"""E12: finite forkless parts of mutation-acyclic rank-4 classes from the box |b|<=R (e7 output): sizes, #acyclic, max M
inside the forkless part, max distance non-fork -> acyclic.  Classes identified by the canonical form of the min element.
usage: python3 e12_finite_yes.py e7_all.jsonl limit nproc"""
import sys, json
from collections import deque
from multiprocessing import Pool
from fk import *


def work(args):
    u, limit = args
    q = tuple(u); n = nverts(q)
    root = q if not is_fork(q, n) else unfork(q, n)['root']
    seen, fin, nfe, over = forkless_bfs(root, n, limit=limit)
    if not fin:
        return None
    key = min(canon(x, n, opp=True) for x in seen)
    acyc = [x for x in seen if is_acyclic(x, n)]
    dist = {x: 0 for x in acyc}; dq = deque(acyc)
    while dq:
        x = dq.popleft()
        for k in range(n):
            y = mutate(x, k, n)
            if y in seen and y not in dist:
                dist[y] = dist[x] + 1; dq.append(y)
    return key, len(seen), len(acyc), max(M(x) for x in seen), max(dist.values()), min(M(x) for x in seen)


def main():
    f, limit, nproc = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    rows = [json.loads(l) for l in open(f)]
    us = [r['u'] for r in rows if r['ans'] == 'YES']
    cls = {}
    ninf = 0
    with Pool(nproc) as P:
        for r in P.imap_unordered(work, [(u, limit) for u in us], chunksize=8):
            if r is None:
                ninf += 1; continue
            cls[r[0]] = r[1:]
    print('YES inputs', len(us), 'with infinite (>limit) forkless part', ninf, 'finite classes', len(cls))
    from collections import Counter
    print('size histogram', sorted(Counter(v[0] for v in cls.values()).items()))
    print('max dist to acyclic histogram', sorted(Counter(v[3] for v in cls.values()).items()))
    big = sorted(cls.items(), key=lambda kv: -kv[1][0])[:8]
    for k, v in big:
        print(k, 'size', v[0], 'acyc', v[1], 'maxM', v[2], 'minM', v[4], 'maxdist', v[3])


if __name__ == '__main__':
    main()
