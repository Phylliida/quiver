"""Exhaustive test of Conjecture G in a ball around the acyclic set of a class.
S = closure of the acyclic seed A under sink/source mutations (= all labelled acyclic quivers of the class, Caldero-Keller).
Multi-source BFS from S through non-forks (exact distances for non-forks: geodesics from non-forks avoid forks,
Warkentin 2.5/2.8).  For every non-fork X with 1 <= d(X) <= R: check M(Y) <= M(X) for every neighbour Y with d(Y)=d(X)-1.
Also records whether some closer neighbour exists with M <= M(X) (S2), number of nodes, and max M seen.
usage: python3 ball.py n Rseed radius nodelimit nproc out.jsonl [seedfile]"""
import sys, os, json, itertools
from multiprocessing import Pool
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../forks/code'))
from fk import mutate, M, W, is_acyclic, is_fork, canon, mat
from e1_forkless import connected

def sinks_sources(q, n):
    A = mat(q, n)
    return [k for k in range(n) if all(A[k][j] >= 0 for j in range(n)) or all(A[k][j] <= 0 for j in range(n))]

def acyclic_set(q, n):
    S = {q}; st = [q]
    while st:
        x = st.pop()
        for k in sinks_sources(x, n):
            y = mutate(x, k, n)
            if y not in S:
                S.add(y); st.append(y)
    return S

def bfs(S, n, Rp, limit):
    dist = {x: 0 for x in S}
    layer = list(S); d = 0
    while d < Rp and layer:
        nxt = []
        for x in layer:
            for k in range(n):
                y = mutate(x, k, n)
                if y in dist or is_fork(y, n):
                    continue
                dist[y] = d + 1; nxt.append(y)
        d += 1; layer = nxt
        if len(dist) > limit:
            return dist, d - 1
    return dist, d


def work(args):
    """Labelled acyclic quivers of a class need not be connected by sink/source mutations (relabelled copies, e.g.
    K4 minus an edge).  Fixpoint: BFS to radius 2R from S, add sink/source closures of every acyclic quiver found,
    repeat.  Afterwards every acyclic quiver within 2R of S is in S, so computed distances <= R are exact."""
    q0, n, R, limit = args
    S = acyclic_set(q0, n)
    rounds = 0
    while True:
        rounds += 1
        dist, Rok = bfs(S, n, 2 * R, limit)
        new = [x for x, dx in dist.items() if dx > 0 and is_acyclic(x, n)]
        if not new:
            break
        for x in new:
            S |= acyclic_set(x, n)
    Rdone = min(R, Rok // 2) if Rok < 2 * R else R
    viol = []; s2fail = []; checked = 0; egn = [0, 0]; egex = []
    for x, dx in dist.items():
        if dx == 0 or dx > Rdone:
            continue
        checked += 1
        mx = M(x); closer = []
        for k in range(n):
            y = mutate(x, k, n)
            if dist.get(y) == dx - 1:
                closer.append((k, M(y)))
        for k in range(n):  # EG: away moves entrywise non-decreasing?
            y = mutate(x, k, n)
            if dist.get(y) == dx + 1 and dx + 1 <= Rdone:
                egn[0] += 1
                if any(abs(a) < abs(b) for a, b in zip(y, x)):
                    egn[1] += 1
                    if len(egex) < 3: egex.append((x, k, y, dx))
        bad = [(k, m) for k, m in closer if m > mx]
        if bad:
            viol.append((x, dx, mx, closer))
        if not any(m <= mx for k, m in closer):
            s2fail.append((x, dx, mx, closer))
    return dict(seed=q0, nacyc=len(S), rounds=rounds, nodes=len(dist), Rdone=Rdone, checked=checked, viol=len(viol),
                s2fail=len(s2fail), ex=viol[:3], ex2=s2fail[:3], eg=egn, egex=egex, maxM=max(M(x) for x in dist))


def main():
    n, Rs, R, limit, nproc, outf = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
    m = n * (n - 1) // 2
    if len(sys.argv) > 7:
        seeds = [tuple(json.loads(l)) for l in open(sys.argv[7])]
    else:
        seeds = set()
        for q in itertools.product(range(Rs + 1), repeat=m):
            if connected(q, n):
                seeds.add(canon(q, n))
        seeds = sorted(seeds)
    print('seeds', len(seeds), flush=True)
    tot = dict(checked=0, viol=0, s2fail=0, nodes=0)
    with Pool(nproc) as P, open(outf, 'w') as f:
        for r in P.imap_unordered(work, [(s, n, R, limit) for s in seeds], chunksize=1):
            f.write(json.dumps(r) + '\n'); f.flush()
            for k in tot:
                tot[k] += r[k]
            if r['viol'] or r['s2fail']:
                print('VIOLATION', r, flush=True)
    print(tot)

if __name__ == '__main__':
    main()
