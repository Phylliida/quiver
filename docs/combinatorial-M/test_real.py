"""Does 0 < incr < 2 hold for REAL weights? (a) all weights >= 1, (b) some weights in (0,1)."""
import numpy as np, random, math
random.seed(5)
def incr(N):
    n = len(N); U = np.eye(n) - N; Phi = -np.linalg.solve(U, U.T)
    w, V = np.linalg.eig(Phi); k = int(np.argmax(abs(w))); rho = w[k]
    if abs(rho.imag) > 1e-9 or rho.real < 1 + 1e-6: return None
    rho = rho.real; km = int(np.argmin(abs(w - 1 / rho)))
    a = V[:, k].real; c = V[:, km].real
    if not ((a > 0).all() or (a < 0).all()) or not ((c > 0).all() or (c < 0).all()): return 'nonpos'
    r = np.abs(c) / np.abs(a)
    return [math.log(r[j] / r[i]) / math.log(rho) for i in range(n) for j in range(n) if N[i, j] > 0]
for label, lo in [('weights >= 1', 1.0), ('weights >= 0.5', 0.5), ('weights >= 0.2', 0.2)]:
    bad = 0; cnt = 0; ext = [9, -9]
    for trial in range(15000):
        n = random.randint(3, 6); N = np.zeros((n, n))
        for i in range(n):
            for j in range(i + 1, n):
                if random.random() < 0.6: N[i, j] = lo + random.expovariate(0.4)
        adj = (N + N.T) > 0; seen = {0}; st = [0]
        while st:
            x = st.pop()
            for y in range(n):
                if adj[x, y] and y not in seen: seen.add(y); st.append(y)
        if len(seen) < n: continue
        res = incr(N)
        if res is None or res == 'nonpos': continue
        cnt += 1; ext = [min(ext[0], min(res)), max(ext[1], max(res))]
        if min(res) <= 0 or max(res) >= 2: bad += 1
    print('%-15s wild cases %5d  violations %4d  increment range [%.4f, %.4f]' % (label, cnt, bad, ext[0], ext[1]))
