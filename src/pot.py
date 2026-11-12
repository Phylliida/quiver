import sys, heapq
sys.path.insert(0, 'src')
from qm import *

def hpot(q): return height(q)
def mpot(q): return max(abs(x) for x in q)
def lpot(q): return tuple(sorted((abs(x) for x in q), reverse=True))

def minimax_pot(q0, n, pot, capM, unlabeled=False, limit=2000000, target=None):
    """minimax Dijkstra w.r.t. potential pot; only quivers with max entry <= capM.
    returns dict quiver -> pass value (max of pot along best path)."""
    key = (lambda q: canon(q, n)) if unlabeled else (lambda q: q)
    s = key(q0)
    best = {s: pot(s)}
    pq = [(pot(s), s)]
    done = set()
    while pq:
        p, q = heapq.heappop(pq)
        if q in done: continue
        done.add(q)
        if target is not None and q == target: return best
        if len(done) > limit: break
        for k in range(n):
            r = key(mutate(q, k, n))
            if mpot(r) > capM: continue
            pr = max(p, pot(r))
            if r not in best or pr < best[r]:
                best[r] = pr
                heapq.heappush(pq, (pr, r))
    return best

def line(q, k, l, n, T):
    """quivers along the {k,l}-line: t>0 starts with mu_k, t<0 starts with mu_l."""
    res = {0: q}
    x = q
    for t in range(1, T + 1):
        x = mutate(x, k if t % 2 == 1 else l, n); res[t] = x
    x = q
    for t in range(1, T + 1):
        x = mutate(x, l if t % 2 == 1 else k, n); res[-t] = x
    return res
