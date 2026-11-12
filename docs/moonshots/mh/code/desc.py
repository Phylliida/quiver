"""Relations between local descent notions and closer neighbours (geo.py outputs).
 ent-desc: mu_k X entrywise <= X in |.|, some strict.  Is k closer (in G)?
 glob: FN global descent vertex (every cyclic triangle has descent at r, i.e. mu_r lowers the opposite edge).
 M-desc: M(mu_k X) < M(X): is k in G?"""
import sys, os, json
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../forks/code'))
from fk import mutate, M, nverts, mat
from collections import Counter

def global_descents(q, n):
    A = mat(q, n); tri = []
    for i in range(n):
        for j in range(n):
            for k in range(n):
                if len({i, j, k}) == 3 and i < j and i < k and A[i][j] > 0 and A[j][k] > 0 and A[k][i] > 0:
                    tri.append((i, j, k))
    if not tri:
        return None
    res = []
    for r in range(n):
        ok = True
        for t in tri:
            if r not in t:
                ok = False; break
            u, v = [x for x in t if x != r]
            c = abs(A[u][v]); a = abs(A[u][r]); b = abs(A[r][v])
            if not abs(a * b - c) < c:
                ok = False; break
        if ok:
            res.append(r)
    return res

if __name__ == "__main__":
  for fn in sys.argv[1:]:
    c = Counter(); ex = []
    for l in open(fn):
        d = json.loads(l)
        if d.get('cap'): continue
        q = tuple(d['u']); n = nverts(q); G = set(d['goodk'])
        for k in range(n):
            y = mutate(q, k, n)
            if all(abs(a) <= abs(b) for a, b in zip(y, q)) and any(abs(a) < abs(b) for a, b in zip(y, q)):
                c['entdesc'] += 1; c['entdesc_in_G'] += k in G
                if k not in G and len(ex) < 3: ex.append((q, k, d['D']))
            if M(y) < M(q):
                c['Mdesc'] += 1; c['Mdesc_in_G'] += k in G
        gd = global_descents(q, n)
        if gd:
            c['has_glob'] += 1; c['glob_in_G'] += all(r in G for r in gd)
        c['X'] += 1
    print(fn, dict(c))
    for e in ex: print('   ent-desc not closer:', e)
