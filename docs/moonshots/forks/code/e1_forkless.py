"""E1: labelled forkless parts of mutation-acyclic classes (acyclic seeds, topological order 0<1<..<n-1, so b_ij >= 0 for i<j).
For each connected seed (up to isomorphism) with entries in [0, R]: BFS through non-forks with cap on max|b| (cap = K*max(R,2))
and node limit.  Output one JSON line per seed:
  seed, finite (closed), size, n_acyclic (acyclic quivers in the forkless part), maxM, maxdist (max over forkless X of the
  BFS distance from the acyclic set, exact when finite by Warkentin Cor 4.5 convexity), counts at caps K/4, K/2, K (growth).
usage: python3 e1_forkless.py n R K limit nproc out.jsonl"""
import sys, json, itertools
from multiprocessing import Pool
from collections import deque
from fk import *


def connected(q, n):
    A = mat(q, n)
    seen = {0}; st = [0]
    while st:
        v = st.pop()
        for w in range(n):
            if A[v][w] != 0 and w not in seen:
                seen.add(w); st.append(w)
    return len(seen) == n


def work(args):
    q0, n, R, K, limit = args
    cap = K * max(R, 2)
    seen, finite, nfe, over = forkless_bfs(q0, n, cap=cap, limit=limit)
    acyc = [x for x in seen if is_acyclic(x, n)]
    # multi-source BFS from acyclic quivers inside the forkless part
    dist = {x: 0 for x in acyc}
    dq = deque(acyc)
    while dq:
        x = dq.popleft()
        for k in range(n):
            y = mutate(x, k, n)
            if y in seen and y not in dist:
                dist[y] = dist[x] + 1
                dq.append(y)
    maxd = max(dist.values()) if dist else None
    # max distance as function of M (for growth analysis)
    byM = {}
    for x, d in dist.items():
        m = M(x)
        byM[m] = max(byM.get(m, 0), d)
    cnt = [sum(1 for x in seen if M(x) <= c) for c in (cap // 4, cap // 2, cap)]
    worst = max(dist, key=lambda x: (dist[x], -M(x))) if dist else None
    return dict(seed=q0, finite=finite, size=len(seen), n_acyclic=len(acyc), maxM=max(M(x) for x in seen),
                maxdist=maxd, cnt=cnt, cap=cap, worst=worst, worstM=M(worst) if worst else None,
                byM=sorted(byM.items())[-6:])


def main():
    n, R, K, limit, nproc, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
    m = n * (n - 1) // 2
    seeds = set()
    for q in itertools.product(range(R + 1), repeat=m):
        if not connected(q, n):
            continue
        c = canon(q, n)
        seeds.add(c)
    seeds = sorted(seeds)
    print('seeds', len(seeds), flush=True)
    with Pool(nproc) as P, open(out, 'w') as f:
        for res in P.imap_unordered(work, [(s, n, R, K, limit) for s in seeds], chunksize=1):
            f.write(json.dumps(res) + '\n'); f.flush()


if __name__ == '__main__':
    main()
