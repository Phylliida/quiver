"""E2: humps in forkless parts of mutation-acyclic classes.
For each acyclic seed (n, entries in [0,R], connected, up to iso): forkless part with cap on max|b| (cap = K*max(R,2)).
For potentials P in {W = sum|b|, M = max|b|, S = sorted |b| descending (lex)}:
  pass(X) = min over paths X -> acyclic inside the forkless part of max P along the path (minimax Dijkstra from the acyclic set).
  Paths through forks never help (Warkentin Tree Lemma / Cor 4.5), so this is exact whenever pass(X) <= cap (W, M).
  local min: X non-acyclic and no non-fork neighbour Y with P(Y) < P(X).
  hump: pass(X) > P(X) (every path to an acyclic quiver first climbs above P(X)).
Also: dist(X) = BFS distance to the acyclic set (upper bound when the part is capped).
usage: python3 e2_humps.py n R K limit nproc out.jsonl"""
import sys, json, itertools, heapq
from multiprocessing import Pool
from collections import deque
from fk import *
from e1_forkless import connected

def Spot(q):
    return tuple(sorted((abs(x) for x in q), reverse=True))

POTS = {'W': W, 'M': M, 'S': Spot}

def work(args):
    q0, n, R, K, limit = args
    cap = K * max(R, 2)
    seen, finite, nfe, over = forkless_bfs(q0, n, cap=cap, limit=limit)
    nodes = list(seen)
    nbr = {x: [y for y in (mutate(x, k, n) for k in range(n)) if y in seen] for x in nodes}
    acyc = [x for x in nodes if is_acyclic(x, n)]
    out = dict(seed=q0, finite=finite, size=len(nodes), cap=cap)
    for name, P in POTS.items():
        pv = {x: P(x) for x in nodes}
        best = {}
        h = [(pv[x], x) for x in acyc]
        heapq.heapify(h)
        while h:
            v, x = heapq.heappop(h)
            if x in best:
                continue
            best[x] = v
            for y in nbr[x]:
                if y not in best:
                    heapq.heappush(h, (max(v, pv[y]), y))
        exact = lambda x: (name == 'S') or (best[x] <= cap)  # S: pass ok if its first entry <= cap
        if name == 'S':
            exact = lambda x: best[x][0] <= cap
        locmin = [x for x in nodes if x not in acyc and all(pv[y] >= pv[x] for y in nbr[x])]
        humps = [x for x in nodes if x in best and exact(x) and best[x] > pv[x]]
        rec = dict(locmin=len(locmin), humps=len(humps))
        if name in ('W', 'M') and humps:
            ex = max(humps, key=lambda x: (best[x] - pv[x], -pv[x]))
            rx = max(humps, key=lambda x: (best[x] / pv[x]))
            rec.update(maxexcess=best[ex] - pv[ex], ex=ex, exP=pv[ex], maxratio=best[rx] / pv[rx], rx=rx, rxP=pv[rx])
        if locmin:
            rec['locmin_ex'] = min(locmin, key=lambda x: pv[x])
        out[name] = rec
    return out

def main():
    n, R, K, limit, nproc, outf = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
    m = n * (n - 1) // 2
    seeds = set()
    for q in itertools.product(range(R + 1), repeat=m):
        if connected(q, n):
            seeds.add(canon(q, n))
    seeds = sorted(seeds)
    print('seeds', len(seeds), flush=True)
    with Pool(nproc) as Pl, open(outf, 'w') as f:
        for res in Pl.imap_unordered(work, [(s, n, R, K, limit) for s in seeds], chunksize=1):
            f.write(json.dumps(res) + '\n'); f.flush()

if __name__ == '__main__':
    main()
