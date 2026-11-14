import numpy as np, random, math
random.seed(3)
exec(open('docs/combinatorial-M/test_slice.py').read().split('bad1 = bad2')[0])
shown = 0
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
    U, Phi, rho, a, c = S; L = math.log(rho) / 2; r = c / a
    edges = [(i, j) for i in range(n) for j in range(n) if N[i, j]]
    dl = {e: math.log(r[e[1]] / r[e[0]]) / math.log(rho) - 1 for e in edges}
    e0 = max(edges, key=lambda e: abs(dl[e])); D = abs(dl[e0])
    if math.cosh(L) >= N[e0] * math.cosh(L * D) - 1e-9: continue
    # check eigen-equations and conservation
    A = rho * N + N.T
    print('rho=%.4f cosh L=%.4f b0=%d D=%.4f b0*cosh(LD)=%.4f' % (rho, math.cosh(L), N[e0], D, N[e0] * math.cosh(L * D)))
    print('  |Aa-(rho+1)a| =', np.abs(A @ a - (rho + 1) * a).max(), ' |A^T c-(rho+1)c| =', np.abs(A.T @ c - (rho + 1) * c).max())
    print('  eigenvalues of Phi:', np.round(np.linalg.eigvals(Phi), 4))
    shown += 1
    if shown == 3: break
