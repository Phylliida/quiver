import sys, heapq
sys.path.insert(0, 'src')
from qm import *
from pot import *

def route_unl(a, b, n, pot, capM, limit=2000000):
    """minimax route from labelled a to anything isomorphic to b. returns (pass, [(k, quiver)])."""
    tgt = canon(b, n)
    best = {canon(a, n): pot(a)}; par = {a: None}; rep = {canon(a, n): a}
    pq = [(pot(a), height(a), a)]; done = set()
    end = None
    while pq:
        p, _, q = heapq.heappop(pq)
        cq = canon(q, n)
        if cq in done: continue
        done.add(cq)
        if cq == tgt: end = q; break
        if len(done) > limit: break
        for k in range(n):
            r = mutate(q, k, n)
            if mpot(r) > capM: continue
            cr = canon(r, n)
            pr = max(p, pot(r))
            if cr not in best or pr < best[cr]:
                best[cr] = pr; par[r] = (q, k); heapq.heappush(pq, (pr, height(r), r))
    if end is None: return None, []
    path = []; x = end
    while par[x] is not None:
        path.append((par[x][1], x)); x = par[x][0]
    return best[tgt], path[::-1]

if __name__ == '__main__':
    n = {6: 4, 10: 5, 15: 6, 3: 3}[len(sys.argv[1].split(","))]
    a = tuple(int(x) for x in sys.argv[1].split(','))
    b = tuple(int(x) for x in sys.argv[2].split(','))
    pot = {'h': hpot, 'M': mpot, 'L': lpot}[sys.argv[3]]
    cap = int(sys.argv[4])
    p, path = route_unl(a, b, n, pot, cap)
    print('pass', p, 'len', len(path)); print('     ', a, height(a))
    for k, x in path: print('  mu', k, x, height(x), mpot(x), 'fork' if fork_points(x, n) else '')
