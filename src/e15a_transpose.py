"""Rank 3 acyclic quiver 1->2 (x), 2->3 (y), 1->3 (z): is the Euler matrix E integrally congruent to E^T (Euler matrix of Q^op)?
brute force over frames with entries in [-B, B]."""
import sys, itertools
B = int(sys.argv[1]) if len(sys.argv) > 1 else 30
def chi(E, u, v): return sum(u[i] * E[i][j] * v[j] for i in range(3) for j in range(3))
def search(E, T):
    rng = range(-B, B + 1)
    roots = [v for v in itertools.product(rng, repeat=3) if chi(E, v, v) == 1]
    for v1 in roots:
        c2 = [v for v in roots if chi(E, v1, v) == T[0][1] and chi(E, v, v1) == T[1][0]]
        if not c2: continue
        c3 = [v for v in roots if chi(E, v1, v) == T[0][2] and chi(E, v, v1) == T[2][0]]
        for v2 in c2:
            for v3 in c3:
                if chi(E, v2, v3) == T[1][2] and chi(E, v3, v2) == T[2][1]:
                    return (v1, v2, v3), len(roots)
    return None, len(roots)
for x, y, z in [(1,2,0),(1,2,1),(1,2,3),(2,3,1),(1,3,2),(2,3,4),(2,4,3),(3,4,2),(1,1,2),(2,3,5),(3,4,5),(2,5,3)]:
    E = [[1, -x, -z], [0, 1, -y], [0, 0, 1]]
    T = [list(r) for r in zip(*E)]
    g, nr = search(E, T)
    print((x, y, z), "roots in box:", nr, " E ~ E^T via columns:", g, flush=True)
