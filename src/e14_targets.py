"""companions (paper convention: U_ij = B[rho_i][rho_j], rho = reverse of the proper order in my convention) of all non-forks
in the forkless part of a quiver, all 4 cuts. usage: e14_targets.py 1|2"""
import sys
sys.path.insert(0, 'src')
from qm import *
from coq import proper_orders
n = 4
B = {1: [[0,-2,-18,21],[2,0,-13,-9],[18,13,0,-6],[-21,9,6,0]], 2: [[0,-2,-9,23],[2,0,-15,-10],[9,15,0,-6],[-23,10,6,0]]}[int(sys.argv[1])]
q0 = from_mat(B); seen = {q0}; st = [q0]
while st:
    q = st.pop()
    for k in range(n):
        r = mutate(q, k, n)
        if not fork_points(r, n) and r not in seen: seen.add(r); st.append(r)
for q in sorted(seen):
    M = mat(q, n); po = proper_orders(q, n); assert len(po) == 1
    rho = list(reversed(po[0]))
    for c in range(n):
        o = rho[c:] + rho[:c]
        print(*[M[o[i]][o[j]] for i in range(n) for j in range(i + 1, n)])
