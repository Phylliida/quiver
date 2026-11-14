"""Numbers for the flow-proof scenes: Q0 = acyclic (2,2,2), the square path, and one axis slice."""
import json, math
import numpy as np
def perron(N):
    n = len(N); U = np.eye(n) - N; Phi = -np.linalg.solve(U, U.T)
    w, V = np.linalg.eig(Phi); k = int(np.argmax(abs(w))); rho = w[k].real
    km = int(np.argmin(abs(w - 1 / rho)))
    return U, Phi, rho, np.abs(V[:, k].real), np.abs(V[:, km].real)
out = {}
# --- the example Q0: 1->2, 1->3, 2->3, two arrows each
N = np.array([[0, 2, 2], [0, 0, 2], [0, 0, 0]], float)
U, Phi, rho, a, c = perron(N)
a /= a.max(); c /= c.max()
arrows = [(0, 1), (0, 2), (1, 2)]
F = {e: rho * N[e] * c[e[0]] * a[e[1]] for e in arrows}
G = {e: N[e] * a[e[0]] * c[e[1]] for e in arrows}
scale = 100 / ((rho + 1) * a[0] * c[0])            # flow through vertex 1 = 100
tri = dict(rho=rho, a=a.tolist(), c=c.tolist(), r=(c / a).tolist(),
           steps={'%d%d' % (e[0] + 1, e[1] + 1): math.log((c[e[1]] / a[e[1]]) / (c[e[0]] / a[e[0]])) / math.log(rho) for e in arrows},
           F={'%d%d' % (e[0] + 1, e[1] + 1): F[e] * scale for e in arrows},
           G={'%d%d' % (e[0] + 1, e[1] + 1): G[e] * scale for e in arrows},
           through=[(rho + 1) * a[k] * c[k] * scale for k in range(3)])
for k in range(3):   # conservation check
    o = sum(F[e] for e in arrows if e[0] == k) + sum(G[e] for e in arrows if e[1] == k)
    i = sum(G[e] for e in arrows if e[0] == k) + sum(F[e] for e in arrows if e[1] == k)
    assert abs(o - i) < 1e-9 and abs(o - (rho + 1) * a[k] * c[k]) < 1e-9
out['tri'] = tri
# --- square path with a weak arrow
N4 = np.zeros((4, 4)); N4[0, 1] = N4[1, 2] = N4[2, 3] = 30; N4[0, 3] = 1
U4, P4, rho4, a4, c4 = perron(N4); r4 = c4 / a4
out['square'] = dict(rho=rho4, steps={'%d%d' % (i + 1, j + 1): math.log(r4[j] / r4[i]) / math.log(rho4)
                                      for i in range(4) for j in range(4) if N4[i, j]})
# --- one axis slice for Q0
P = np.linalg.inv(U.T)
p = lambda x: -c @ U @ x; q = lambda x: -a @ U @ x
uP = [p(P[:, i]) / q(P[:, i]) for i in range(3)]
u = math.exp(sum(math.log(v) for v in uP) / 3 + 0.37)
ms = [math.floor(math.log(uP[i] / u) / (2 * math.log(rho))) + 1 for i in range(3)]
X = np.array([np.linalg.matrix_power(np.linalg.inv(Phi), m) @ P[:, i] if m >= 0 else np.linalg.matrix_power(Phi, -m) @ P[:, i]
              for i, m in enumerate(ms)]).T
Gam = np.linalg.inv(X.T @ U)
Gram = Gam.T @ U @ Gam
rows = []
for k in range(3):
    A = p(X[:, k]) / q(X[:, k]); B = rho ** 2 * A
    f = lambda t: t * q(Gam[:, k]) - p(Gam[:, k])
    rows.append(dict(A=A, B=B, fA=f(A), fB=f(B), fu=f(u), m=ms[k]))
out['slice'] = dict(u=u, rows=rows, gram=np.round(Gram, 6).tolist(), gamma=np.round(Gam, 6).T.tolist(),
                    section=[[int(m), i] for i, m in enumerate(ms)])
json.dump(out, open('/home/bepis/math/quiver-mutation/video/data/flow.json', 'w'), indent=1)
print(json.dumps(out, indent=1)[:2500])
