"""Along a geodesic A = X_D ... X_0 = X (A acyclic nearest), compute c-vectors of each X_i relative to A, report
heights, signs and green/red nature of each outward step.  usage: python3 cvgeo.py 'q'"""
import sys, ast
from showgeo import geodesic
from cv import *
from fk import M, W, nverts

q = tuple(ast.literal_eval(sys.argv[1])); n = nverts(q)
path = geodesic(q)  # list of (k, x) from q to A
A = path[-1][1]
seq = [k for k, x in path][::-1]   # from A back to q: reverse order of vertices
E = ext_init(A)
print('A', A)
for k in seq:
    ck = cvecs(E)[k]
    sgn = '+' if sum(ck) > 0 else '-'
    E = ext_mutate(E, k)
    cs = cvecs(E)
    print('mu', k, 'green' if sgn == '+' else 'red ', 'B', B_of(E), 'M', M(B_of(E)), 'c', cs, 'ht', [sum(abs(v) for v in c) for c in cs])
