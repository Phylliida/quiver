"""Descent of B=(58,-574,10) at order (1,2,3), s=1.37, transported to Q0=(2,2,2) coordinates via L(e_k)=c-vector k.
Writes data/descent3.json: steps (basis in companion coords, L-images, heights), target functional vector in Q0 coords."""
import sys, json
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/video/tools')
import mutation_acyclic_float as M
from trace3 import trace_descent
from mpmath import mpf, matrix as mpm
B = M.from_upper([58, -574, 10], 3)
r = M.decide(B); cert = r.certificate
V = cert['c_vectors']                       # L(e_k) = V[k] in Q0 coords
od = M.OrderData(B, cert['order']); U = od.U
s = mpf(cert['s']); phi = [s*od.lam_p[k] + od.lam_m[k]/s for k in range(3)]
steps, Gs = trace_descent(U, phi)
U0 = [[1,-2,-2],[0,1,-2],[0,0,1]]
def chi0(x, y): return sum(x[i]*U0[i][j]*y[j] for i in range(3) for j in range(3))
def chiU(x, y): return sum(x[i]*U[i][j]*y[j] for i in range(3) for j in range(3))
# check key fact: chi0 Gram of c-vectors == U
G = [[chi0(V[a], V[b]) for b in range(3)] for a in range(3)]
print('Gram of c-vectors', G, 'U', U); assert G == U
L = lambda g: [sum(g[k]*V[k][i] for k in range(3)) for i in range(3)]
out = []
for st in steps:
    basis, mv = (st, None) if not isinstance(st, tuple) else st
    hts = [float(sum(phi[k]*v[k] for k in range(3))) for v in basis]
    out.append(dict(basis=basis, L=[L(v) for v in basis], move=mv, heights=hts))
    print(basis, [round(h, 4) for h in hts], mv)
# transported functional: phi o L^{-1} as row vector in Q0 coords
Lm = mpm([[V[k][i] for k in range(3)] for i in range(3)])   # columns = V[k]
phiQ = (mpm([phi]) * Lm**-1)
S0 = [[2,-2,-2],[-2,2,-2],[-2,-2,2]]
x = (mpm(S0)**-1) * phiQ.T
final = steps[-1][0]
GU = [[chiU(final[a], final[b]) for b in range(3)] for a in range(3)]
print('final chi_U gram', GU, 'pi', cert['pi'])
json.dump(dict(steps=out, phi_vec_Q0=[float(x[i]) for i in range(3)], cvec=V, U=U, final_gram=GU, pi=cert['pi'],
               signs=cert['signs']), open('/home/bepis/math/quiver-mutation/video/data/descent3.json', 'w'))
