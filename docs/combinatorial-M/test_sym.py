"""Is 1 < r_j/r_k < t^2 (arrow k->j, r = left/right PF vector of M(t)) true for all t > 1, or only at t = rho?"""
import numpy as np, random
random.seed(11)
def lr(M):
    w, V = np.linalg.eig(M); k = int(np.argmax(w.real)); a = np.abs(V[:, k].real)
    w2, V2 = np.linalg.eig(M.T); k2 = int(np.argmax(w2.real)); c = np.abs(V2[:, k2].real)
    return w[k].real, a, c
fails = {}; cnt = 0
for trial in range(3000):
    n = random.randint(3, 7); N = np.zeros((n, n))
    for i in range(n):
        for j in range(i + 1, n):
            if random.random() < 0.55: N[i, j] = random.choice([1, 1, 2, 3, 7])
    adj = (N + N.T) > 0; seen = {0}; st = [0]
    while st:
        x = st.pop()
        for y in range(n):
            if adj[x, y] and y not in seen: seen.add(y); st.append(y)
    if len(seen) < n: continue
    # rho for this quiver (if wild)
    U = np.eye(n) - N; Phi = -np.linalg.solve(U, U.T); ev = np.linalg.eigvals(Phi); rho = max(abs(ev))
    ts = [1.01, 1.5, 3, 10, 100] + ([rho] if rho > 1 + 1e-7 else [])
    for t in ts:
        lam, a, c = lr(t * N + N.T); r = c / a; cnt += 1
        bad = any(N[k, j] and not (1 < r[j] / r[k] < t * t) for k in range(n) for j in range(k + 1, n))
        key = 'rho' if t == rho else t
        fails[key] = fails.get(key, 0) + bad
print('cases', cnt, 'failures by t:', fails)
