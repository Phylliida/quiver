import sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic_float as M
up = lambda B: [B[i][j] for i in range(len(B)) for j in range(i+1, len(B))]
B0 = M.from_upper([2,1,0,3,1,2], 4)
B = B0
for k in [2,4,1,3,2]:
    B = M.mutate(B, k-1)
print('B', up(B))
C = B; path = []
for k in [2,3,1,4,2]:
    C = M.mutate(C, k-1); path.append(up(C))
print('reverse path', path, 'acyclic end', M.is_acyclic(C))
r = M.decide(B); print(r, r.certificate['order'], r.certificate['m'], r.certificate['signs']); print('acyclic', up(r.certificate['acyclic'])); print('C', r.certificate['c_vectors']); print('gamma', r.certificate['gamma']); print(r.seconds)
Q = M.from_upper([1,2,-2,0,-2,2], 4); Qp = M.from_upper([-1,2,0,0,-2,-2], 4)
rq = M.decide(Q); rqp = M.decide(Qp)
print('Q', rq, rq.stats); print('Qp', rqp, M.is_acyclic(Qp))
