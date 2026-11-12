"""Geodesic variants of MH.
For each input X (YES, non-acyclic, non-fork), BFS (labelled) from X to the first layer D containing an acyclic quiver.
good(Y) = Y lies on a geodesic X -> acyclic (dist_X(Y) + dist(Y, acyclic set restricted to layer D) = D, computed in the BFS DAG).
Checks:
 S2  : some good neighbour Y with M(Y) <= M(X)
 S1p : some geodesic with max M <= M(X)
 S1  : some geodesic with M non-increasing step by step
usage: python3 geo.py infile(jsonl with u, ans) nproc out.jsonl [maxnodes]"""
import sys, json, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../forks/code'))
from fk import mutate, M, W, is_acyclic, is_fork, nverts
from multiprocessing import Pool


def geo(q, n, maxnodes=2 * 10 ** 6):
    layers = [[q]]
    seen = {q: 0}
    while True:
        cur = layers[-1]
        if any(is_acyclic(x, n) for x in cur):
            break
        nxt = []
        d = len(layers)
        for x in cur:
            for k in range(n):
                y = mutate(x, k, n)
                if y not in seen:
                    if is_fork(y, n):  # Warkentin 2.5/2.8: a fork reached from a non-fork points back; its subtree is all forks
                        continue
                    seen[y] = d
                    nxt.append(y)
        layers.append(nxt)
        if len(seen) > maxnodes:
            return None
    D = len(layers) - 1
    m0 = M(q)
    # backward: three flags per node: good (on geodesic), goodP (geodesic to acyclic staying <= m0 from here), goodMono
    good = {x: True for x in layers[D] if is_acyclic(x, n)}
    goodP = {x: True for x in good if M(x) <= m0}
    goodMono = dict(goodP)  # mono: need M(next) <= M(cur); handled below
    for d in range(D - 1, -1, -1):
        for x in layers[d]:
            g = gp = gm = False
            mx = M(x)
            for k in range(n):
                y = mutate(x, k, n)
                if seen.get(y) == d + 1:
                    if good.get(y):
                        g = True
                        if goodP.get(y) and mx <= m0:
                            gp = True
                        if goodMono.get(y) and M(y) <= mx:
                            gm = True
            if g:
                good[x] = True
            if gp:
                goodP[x] = True
            if gm:
                goodMono[x] = True
    nb = [(k, mutate(q, k, n)) for k in range(n)]
    gn = [(k, y) for k, y in nb if good.get(y)]
    s2 = any(M(y) <= m0 for k, y in gn)
    ent = any(all(abs(a) <= abs(b) for a, b in zip(y, q)) for k, y in gn)
    return dict(D=D, S2=s2, S1p=bool(goodP.get(q)), S1=bool(goodMono.get(q)), nodes=len(seen),
                ngood=len(gn), goodM=[M(y) for k, y in gn], goodk=[k for k, y in gn], ent=ent,
                nbM=[M(y) for k, y in nb])


def work(args):
    q, maxnodes = args
    n = nverts(q)
    r = geo(q, n, maxnodes)
    if r is None:
        return dict(u=q, cap=True)
    r['u'] = q
    r['M'] = M(q)
    return r


def main():
    inf, nproc, outf = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    maxnodes = int(sys.argv[4]) if len(sys.argv) > 4 else 2 * 10 ** 6
    qs = []
    for l in open(inf):
        d = json.loads(l)
        if d.get('ans', 'YES') != 'YES':
            continue
        q = tuple(d['u'])
        n = nverts(q)
        if is_acyclic(q, n) or is_fork(q, n):
            continue
        qs.append(q)
    print('inputs', len(qs), flush=True)
    cnt = {'S2': 0, 'S1p': 0, 'S1': 0, 'n': 0, 'cap': 0}
    Dh = {}
    with Pool(nproc) as P, open(outf, 'w') as f:
        for r in P.imap_unordered(work, [(q, maxnodes) for q in qs], chunksize=8):
            f.write(json.dumps(r) + '\n')
            if r.get('cap'):
                cnt['cap'] += 1
                continue
            cnt['n'] += 1
            Dh[r['D']] = Dh.get(r['D'], 0) + 1
            for k in ('S2', 'S1p', 'S1'):
                cnt[k] += r[k]
    print(cnt)
    print('D hist', sorted(Dh.items()))


if __name__ == '__main__':
    main()
