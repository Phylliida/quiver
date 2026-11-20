import sys, time
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
from mutation_acyclic_bounded_lean import decide_c
cases = [("n0", (), [0, 1]),
         ("n1", ((0,),), [0, 1, 2]),
         ("z2", ((0, 0), (0, 0)), [0, 1]),
         ("b1", ((0, 1), (-1, 0)), [0, 1, 2]),
         ("b2", ((0, 2), (-2, 0)), [1, 2]),
         ("b3", ((0, 3), (-3, 0)), [1, 2])]
for name, B, Xs in cases:
    for X in Xs:
        t = time.time()
        v, c = decide_c(B, X=X)
        print(name, X, v, c, f"({time.time()-t:.1f}s)", flush=True)
