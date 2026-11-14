"""Test Claim G: x(t) = PF vector of M(t) = t N + N^T; for every arrow k->j, sigma = dlog(x_j/x_k)/dlog t lies in (-1, 0)."""
import numpy as np, random
random.seed(7)
def pf(M):
    w, V = np.linalg.eig(M); k = int(np.argmax(w.real)); v = np.abs(V[:, k].real); return w[k].real, v / v.sum()
def sig(N, t, h=1e-5):
    _, x1 = pf(t * np.exp(-h) * N + N.T); _, x2 = pf(t * np.exp(h) * N + N.T)
    return (np.log(x2) - np.log(x1)) / (2 * h)
worst_lo, worst_hi, cnt = 0, -1, 0
for trial in range(4000):
    n = random.randint(2, 7); N = np.zeros((n, n))
    for i in range(n):
        for j in range(i + 1, n):
            if random.random() < 0.55: N[i, j] = random.choice([1, 1, 2, 3, 7])
    adj = (N + N.T) > 0; seen = {0}; st = [0]
    while st:
        x = st.pop()
        for y in range(n):
            if adj[x, y] and y not in seen: seen.add(y); st.append(y)
    if len(seen) < n: continue
    for t in [1e-3, 0.05, 0.3, 1, 3, 20, 1e3]:
        s = sig(N, t); cnt += 1
        for i in range(n):
            for j in range(i + 1, n):
                if N[i, j]:
                    v = s[j] - s[i]
                    worst_lo = min(worst_lo, v); worst_hi = max(worst_hi, v)
                    if not (-1 < v < 0): print('VIOLATION n=%d t=%g arrow %d->%d sigma=%.6f' % (n, t, i, j, v)); print(N)
print('cases', cnt, ' sigma range over all arrows: [%.6f, %.6f]' % (worst_lo, worst_hi))
