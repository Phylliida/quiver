import sys, heapq
sys.path.insert(0, 'src')
from qm import *
from pot import *
n = 4
def route(a, b, pot, capM):
    best = {a: pot(a)}; par = {a: None}; pq = [(pot(a), a)]; done = set()
    while pq:
        p, q = heapq.heappop(pq)
        if q in done: continue
        done.add(q)
        if q == b: break
        for k in range(n):
            r = mutate(q, k, n)
            if mpot(r) > capM: continue
            pr = max(p, pot(r))
            if r not in best or pr < best[r]:
                best[r] = pr; par[r] = (q, k); heapq.heappush(pq, (pr, r))
    path = []; x = b
    while par[x] is not None:
        path.append((par[x][1], x)); x = par[x][0]
    return best[b], path[::-1]
B, m, c = (int(x) for x in sys.argv[1:4])
t1 = int(sys.argv[4])
q = (m, -1, B, -B, 1, -c)
L = line(q, 0, 1, n, 9)
for name, pot in (('h', hpot), ('M', mpot)):
    p, path = route(L[t1], L[-t1], pot, 3 * c)
    print(name, 'pass', p, 'len', len(path))
    print('   start', L[t1], height(L[t1]))
    for k, x in path:
        print('   mu', k, x, height(x), mpot(x))
