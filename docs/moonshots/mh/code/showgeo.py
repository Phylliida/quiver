"""Print one geodesic (BFS through non-forks) from X to the acyclic set, with M, W, fork flag per step.
usage: python3 showgeo.py 'q tuple'"""
import sys, os, ast
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../forks/code'))
from fk import mutate, M, W, is_acyclic, is_fork, nverts

def geodesic(q):
    n = nverts(q)
    par = {q: None}
    layer = [q]
    while not any(is_acyclic(x, n) for x in layer):
        nxt = []
        for x in layer:
            for k in range(n):
                y = mutate(x, k, n)
                if y in par or is_fork(y, n):
                    continue
                par[y] = (x, k)
                nxt.append(y)
        layer = nxt
    end = [x for x in layer if is_acyclic(x, n)][0]
    path = []
    x = end
    while par[x] is not None:
        p, k = par[x]
        path.append((k, x))
        x = p
    return path[::-1]

if __name__ == '__main__':
    q = tuple(ast.literal_eval(sys.argv[1]))
    print('start', q, 'M', M(q), 'W', W(q))
    for k, x in geodesic(q):
        print('mu', k, '->', x, 'M', M(x), 'W', W(x))
