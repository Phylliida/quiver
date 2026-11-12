"""c-vectors of X relative to the acyclic endpoint A of a geodesic; where is the closer vertex k?"""
import sys, os, json, random
from collections import Counter
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../forks/code'))
from fk import mutate, M, nverts
from green import dag
from cv import ext_init, ext_mutate, cvecs, B_of

c = Counter()
for fn in sys.argv[1:]:
    for l in open(fn):
        d = json.loads(l)
        if d.get('cap') or d['ngood'] != 1: continue
        q = tuple(d['u']); n = nverts(q); k0 = d['goodk'][0]
        seen, good, D = dag(q, n)
        x = q; path = []
        for dd in range(D):
            ks = [k for k in range(n) if seen.get(mutate(x, k, n)) == dd + 1 and mutate(x, k, n) in good]
            k = ks[0]; path.append(k); x = mutate(x, k, n)
        E = ext_init(x)
        for k in reversed(path):
            E = ext_mutate(E, k)
        assert B_of(E) == q
        cs = cvecs(E)
        ht = [sum(abs(v) for v in cc) for cc in cs]
        sg = ['+' if sum(cc) > 0 else '-' for cc in cs]
        c[('sign_k', sg[k0])] += 1
        c[('k_maxht', ht[k0] == max(ht))] += 1
        c[('k_minht', ht[k0] == min(ht))] += 1
        neg = sg.count('-')
        c[('nneg', neg, 'D', min(D, 6))] += 1
for k, v in sorted(c.items(), key=str): print(k, v)
