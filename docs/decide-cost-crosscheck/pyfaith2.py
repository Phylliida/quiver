import sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
from mutation_acyclic_bounded_lean import cert_search_c, bfs_step_c, iter_c
for X, M in [(0, ((0,0),(0,0))), (1, ((0,0),(0,0))), (0, ((0,1),(-1,0))), (1, ((0,1),(-1,0))),
             (1, ((0,-1),(1,0))), (1, ((0,2),(-2,0))), (1, ((0,3),(-3,0)))]:
    v, c = cert_search_c(X, M); print(f"({str(v).lower()}, {c})")
for K, B in [(2, ((0,0),(0,0))), (2, ((0,1),(-1,0))), (3, ((0,3),(-3,0)))]:
    out = []
    for j in range(4):
        R, c = iter_c(lambda S: bfs_step_c(K, S), j, frozenset([B]))
        out.append(f"({len(R)}, {c})")
    print("[" + ", ".join(out) + "]")
