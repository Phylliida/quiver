"""E2b: M-humps with truncation-safe exploration.
Explore the forkless part from the seed in order of minimax level lev(X) = min over forkless paths seed->X of max M (Dijkstra).
Stop after `limit` finalized nodes; L* = level of the first unfinalized node (inf if exhausted, cap+1 if only the cap stopped us).
Then for every finalized X with lev(X) < L*: pass(X) (minimax M to the acyclic set inside the finalized graph) is EXACT when
pass(X) < L*  (a better path has max < L*, hence all its nodes have lev < L* and are finalized).
Reports: humps (exact pass > M(X)), max excess, examples; W-humps similarly (W potential, exactness when W-pass < L*, since M <= W).
usage: python3 e2b_humps.py n R cap limit nproc out.jsonl [seedfile]"""
import sys, json, itertools, heapq
from multiprocessing import Pool
from fk import *
from e1_forkless import connected


def explore(q0, n, cap, limit):
    lev = {}
    h = [(M(q0), q0)]
    best = {q0: M(q0)}
    while h:
        l, x = heapq.heappop(h)
        if x in lev:
            continue
        if len(lev) >= limit:
            return lev, l
        lev[x] = l
        for k in range(n):
            y = mutate(x, k, n)
            if y in lev:
                continue
            my = M(y)
            if my > cap:
                continue
            nl = max(l, my)
            if nl < best.get(y, 10 ** 18):
                if is_fork(y, n):
                    best[y] = -1  # never push forks
                    continue
                best[y] = nl
                heapq.heappush(h, (nl, y))
    return lev, float('inf')


def minimax_from(sources, nodes, nbr, P):
    best = {}
    h = [(P(x), x) for x in sources]
    heapq.heapify(h)
    while h:
        v, x = heapq.heappop(h)
        if x in best:
            continue
        best[x] = v
        for y in nbr[x]:
            if y not in best:
                heapq.heappush(h, (max(v, P(y)), y))
    return best


def work(args):
    q0, n, cap, limit = args
    lev, Lstar = explore(q0, n, cap, limit)
    nodes = lev
    nbr = {x: [y for y in (mutate(x, k, n) for k in range(n)) if y in nodes] for x in nodes}
    acyc = [x for x in nodes if is_acyclic(x, n)]
    out = dict(seed=q0, size=len(nodes), Lstar=Lstar if Lstar != float('inf') else None, nacyc=len(acyc))
    for name, P in (('M', M), ('W', W)):
        best = minimax_from(acyc, nodes, nbr, P)
        ok = [x for x in nodes if lev[x] < Lstar and x in best and best[x] < Lstar]
        hum = [x for x in ok if best[x] > P(x)]
        unreached = [x for x in nodes if lev[x] < Lstar and x not in best]
        rec = dict(checked=len(ok), humps=len(hum), unreached=len(unreached))
        if hum:
            ex = max(hum, key=lambda x: (best[x] - P(x), -P(x)))
            rec.update(maxexcess=best[ex] - P(ex), ex=ex, exP=P(ex), expass=best[ex])
        out[name] = rec
    return out


def main():
    n, R, cap, limit, nproc, outf = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
    m = n * (n - 1) // 2
    if len(sys.argv) > 7:
        seeds = [tuple(json.loads(l)) for l in open(sys.argv[7])]
    else:
        seeds = set()
        for q in itertools.product(range(R + 1), repeat=m):
            if connected(q, n):
                seeds.add(canon(q, n))
        seeds = sorted(seeds)
    print('seeds', len(seeds), flush=True)
    with Pool(nproc) as Pl, open(outf, 'w') as f:
        for res in Pl.imap_unordered(work, [(s, n, cap, limit) for s in seeds], chunksize=1):
            f.write(json.dumps(res) + '\n'); f.flush()
            if res['M']['humps']:
                print('M-HUMP', res, flush=True)


if __name__ == '__main__':
    main()
