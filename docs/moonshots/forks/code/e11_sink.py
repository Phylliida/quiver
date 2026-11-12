"""E11: Ervin's construction (2306.07502, text after Cor 3.7): rank-3 quiver T mutation-equivalent to an abundant acyclic quiver
(a fork deep in its tree) + a sink l with s arrows from each vertex of T.  Size of the (finite?) forkless part vs depth of T.
usage: python3 e11_sink.py"""
import random, sys
from fk import *

rng = random.Random(5)
print('depth  s  M(T)        finite size  #acyclic  maxM(forkless)/M(input)')
for s in (2, 3):
    for depth in (0, 1, 2, 3, 4, 5, 6, 8, 10):
        for trial in range(3):
            a, b, c = [rng.randint(2, 4) for _ in range(3)]
            T = (a, b, c)  # acyclic 0->1, 0->2, 1->2
            # walk up the fork tree: first a non-source/sink mutation (vertex 1), then never the current por
            word = []
            if depth:
                T = mutate(T, 1, 3); word.append(1); last = 1
                for _ in range(depth - 1):
                    k = rng.choice([v for v in range(3) if v != last])
                    T = mutate(T, k, 3); word.append(k); last = k
            A = mat(T, 3)
            B = [[0] * 4 for _ in range(4)]
            for i in range(3):
                for j in range(3):
                    B[i][j] = A[i][j]
                B[i][3] = s; B[3][i] = -s
            q = from_mat(B)
            root = q if not is_fork(q, 4) else unfork(q, 4)['root']
            seen, fin, nfe, over = forkless_bfs(root, 4, limit=200000)
            nac = sum(1 for x in seen if is_acyclic(x, 4))
            print('%5d %2d %-12d %-6s %-5d %-9d %.3g' % (depth, s, M(T), fin, len(seen), nac, max(M(x) for x in seen) / M(q)), flush=True)
