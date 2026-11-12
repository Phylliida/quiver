"""For each input X: compute the BFS DAG of geodesics X -> acyclic (non-forks), sample up to S random geodesics, and test
whether, read from the acyclic end A, each step is green (mutated c-vector positive relative to A).
Also test monotonicity of c-vector heights along the geodesic (per label).
usage: python3 green.py geo_input.jsonl S nproc"""
import sys, os, json, random
from multiprocessing import Pool
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../forks/code'))
from fk import mutate, M, is_acyclic, is_fork, nverts
from cv import ext_init, ext_mutate, cvecs

def dag(q, n):
    layers = [[q]]; seen = {q: 0}
    while not any(is_acyclic(x, n) for x in layers[-1]):
        nxt = []; d = len(layers)
        for x in layers[-1]:
            for k in range(n):
                y = mutate(x, k, n)
                if y not in seen and not is_fork(y, n):
                    seen[y] = d; nxt.append(y)
        layers.append(nxt)
    D = len(layers) - 1
    good = {x for x in layers[D] if is_acyclic(x, n)}
    for d in range(D - 1, -1, -1):
        for x in layers[d]:
            if any(mutate(x, k, n) in good and seen.get(mutate(x, k, n)) == d + 1 for k in range(n)):
                good.add(x)
    return seen, good, D

def work(args):
    q, S, seed = args
    n = nverts(q); rng = random.Random(seed)
    seen, good, D = dag(q, n)
    res = dict(u=q, D=D, green_all=True, green_some=False, htmono_all=True)
    for s in range(S):
        x = q; path = []
        for d in range(D):
            ks = [k for k in range(n) if seen.get(mutate(x, k, n)) == d + 1 and mutate(x, k, n) in good]
            k = rng.choice(ks); path.append(k); x = mutate(x, k, n)
        A = x; E = ext_init(A); g = True; hm = True
        prevh = [1] * n
        for k in reversed(path):
            ck = cvecs(E)[k]
            if sum(ck) < 0:
                g = False
            E = ext_mutate(E, k)
            h = [sum(abs(v) for v in c) for c in cvecs(E)]
            if any(h[j] < prevh[j] for j in range(n)):
                hm = False
            prevh = h
        res['green_all'] &= g; res['green_some'] |= g; res['htmono_all'] &= hm
    return res

if __name__ == '__main__':
    fn, S, nproc = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    qs = []
    for l in open(fn):
        d = json.loads(l)
        if not d.get('cap'):
            qs.append(tuple(d['u']))
    from collections import Counter
    c = Counter()
    with Pool(nproc) as P:
        for i, r in enumerate(P.imap_unordered(work, [(q, S, i) for i, q in enumerate(qs)], chunksize=4)):
            c[('green_all', r['green_all'])] += 1; c[('green_some', r['green_some'])] += 1; c[('htmono', r['htmono_all'])] += 1
            if not r['green_some'] and c[('green_some', False)] <= 3:
                print('NONGREEN', r)
    print(fn, dict(c))
