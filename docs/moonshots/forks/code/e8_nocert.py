"""E8: unconditional NO certificates for NO* inputs.  BFS over the forkless part from the root WITHOUT the M cap
(and test also the fork neighbours), applying the proved filters of fdecide.no_test (bad triangle [BBH + BMR08 Cor 5.3],
cyclic In/Out [Warkentin Rem 2.2 / Neville ATP], no proper cyclic order [Neville ATP Thm 1.1], all on quivers of the class).
Reports for each input the number of nodes / M level at which a certificate appears.
usage: python3 e8_nocert.py nostar.jsonl limit nproc out.jsonl"""
import sys, json
from collections import deque
from multiprocessing import Pool
from fk import *
from fdecide import no_test


def work(args):
    u, limit = args
    q = tuple(u); n = nverts(q)
    uf = unfork(q, n)
    root = uf['root']
    seen = {root}
    dq = deque([root])
    cnt = 0
    while dq:
        x = dq.popleft()
        cnt += 1
        why = no_test(x, n, proper=(n <= 6))
        if why:
            return dict(u=u, cert=why, nodes=cnt, Mcert=M(x), Mroot=M(root), x=x)
        for k in range(n):
            y = mutate(x, k, n)
            if y in seen:
                continue
            seen.add(y)
            if is_fork(y, n):
                why = no_test(y, n, proper=(n <= 6))
                if why:
                    return dict(u=u, cert='fork nbr: ' + why, nodes=cnt, Mcert=M(y), Mroot=M(root), x=y)
                continue
            dq.append(y)
        if cnt >= limit:
            break
    return dict(u=u, cert=None, nodes=cnt, exhausted=not dq, Mroot=M(root))


def main():
    f, limit, nproc, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    rows = [json.loads(l) for l in open(f)]
    rows = [r['u'] if isinstance(r, dict) else r for r in rows]
    res = {'cert': 0, 'none': 0}
    with Pool(nproc) as P, open(out, 'w') as g:
        for r in P.imap_unordered(work, [(u, limit) for u in rows], chunksize=4):
            g.write(json.dumps(r) + '\n')
            res['cert' if r['cert'] else 'none'] += 1
    print(res)


if __name__ == '__main__':
    main()
