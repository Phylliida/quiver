"""Checks for the combinatorial proof.
(1) flow argument: at the edge e0 maximizing |delta|, cosh L >= b0 cosh(L D)  (and D < 1).
(2) slice-chamber theorem: for generic u, Sigma_u = first element of each tau-orbit with u(X) < u;
    Gamma = chi0-dual basis of the section classes; check Gram(Gamma) is an acyclic Euler matrix
    (after reordering), the elements are real roots (<g,g> = 2), and phi_u(gamma) > 0 for all gamma."""
import numpy as np, random, math, itertools
random.seed(3)
def setup(N):
    n = len(N); U = np.eye(n) - N; Phi = -np.linalg.solve(U, U.T)
    w, V = np.linalg.eig(Phi); k = int(np.argmax(abs(w))); rho = w[k]
    if abs(rho.imag) > 1e-9 or rho.real < 1 + 1e-6: return None
    rho = rho.real; km = int(np.argmin(abs(w - 1 / rho)))
    a = np.abs(V[:, k].real); c = np.abs(V[:, km].real)
    return U, Phi, rho, a, c
def acyclic_euler(G):
    n = len(G); rem = list(range(n)); order = []
    while rem:
        cand = [v for v in rem if all(abs(G[x][v]) < 1e-9 for x in rem if x != v)]
        if not cand: return False
        order.append(cand[0]); rem.remove(cand[0])
    Gs = G[np.ix_(order, order)]
    return np.allclose(np.diag(Gs), 1) and np.allclose(np.tril(Gs, -1), 0) and (np.triu(Gs, 1) <= 1e-9).all()
bad1 = bad2 = cnt = 0; maxD = 0
for trial in range(3000):
    n = random.randint(3, 6); N = np.zeros((n, n))
    for i in range(n):
        for j in range(i + 1, n):
            if random.random() < 0.6: N[i, j] = random.choice([1, 1, 2, 3])
    adj = (N + N.T) > 0; seen = {0}; st = [0]
    while st:
        x = st.pop()
        for y in range(n):
            if adj[x, y] and y not in seen: seen.add(y); st.append(y)
    if len(seen) < n: continue
    S = setup(N)
    if S is None: continue
    U, Phi, rho, a, c = S; cnt += 1; L = math.log(rho) / 2; r = c / a
    edges = [(i, j) for i in range(n) for j in range(n) if N[i, j]]
    dl = {e: math.log(r[e[1]] / r[e[0]]) / math.log(rho) - 1 for e in edges}
    e0 = max(edges, key=lambda e: abs(dl[e])); D = abs(dl[e0]); maxD = max(maxD, D)
    if D >= 1 or (D > 1e-9 and math.cosh(L) < N[e0] * math.cosh(L * D) * (1 - 1e-12)): bad1 += 1
    # (2) slice chamber
    P = np.linalg.inv(U.T)                     # columns p_i
    chi = lambda x, y: x @ U @ y
    p = lambda x: -chi(c, x); q = lambda x: -chi(a, x)
    Phinv = np.linalg.inv(Phi)
    uP = [p(P[:, i]) / q(P[:, i]) for i in range(n)]
    for _ in range(4):
        u = math.exp(random.uniform(math.log(min(uP)) - 3, math.log(max(uP)) + 3))
        sec = []
        for i in range(n):          # smallest m (any integer) with u(Phi^{-m} p_i) = rho^{-2m} uP_i < u
            m = math.floor(math.log(uP[i] / u) / (2 * math.log(rho))) + 1
            sec.append(np.linalg.matrix_power(Phinv, m) @ P[:, i] if m >= 0 else np.linalg.matrix_power(Phi, -m) @ P[:, i])
        X = np.array(sec).T                     # columns = section classes
        Gam = np.linalg.solve((X.T @ U).T, np.eye(n)).T if False else np.linalg.inv(X.T @ U)   # rows? solve chi(x_k, g_l) = delta
        Gam = np.linalg.inv(X.T @ U)            # columns g_l with X^T U g_l = e_l
        G = Gam.T @ U @ Gam
        sym = Gam.T @ (U + U.T) @ Gam
        phi = lambda x: u * q(x) - p(x)
        ok = acyclic_euler(np.round(G, 6)) and np.allclose(np.diag(sym), 2) and all(phi(Gam[:, l]) > 0 for l in range(n)) \
            and np.allclose(Gam, np.round(Gam), atol=1e-6)
        if not ok: bad2 += 1
print('quivers', cnt, '| flow-argument failures', bad1, '(max D = %.6f)' % maxD, '| slice-chamber failures', bad2, 'of', 4 * cnt)
