import numpy as np, math
def data(N):
    n = len(N); U = np.eye(n) - N; Phi = -np.linalg.solve(U, U.T)
    w, V = np.linalg.eig(Phi); k = int(np.argmax(abs(w))); rho = w[k].real
    km = int(np.argmin(abs(w - 1 / rho)))
    a = np.abs(V[:, k].real); c = np.abs(V[:, km].real)
    return rho, a, c
def report(name, N):
    rho, a, c = data(N); r = c / a; L = math.log(rho) / 2
    out = []
    for i in range(len(N)):
        for j in range(len(N)):
            if N[i, j]:
                d = math.log(r[j] / r[i]) / math.log(rho)
                out.append('%d->%d(b=%d): incr=%.4f' % (i + 1, j + 1, N[i, j], d))
    print(name, 'rho=%.3g' % rho, '; '.join(out))
for B in [2, 3, 5, 10, 30]:
    N = np.zeros((3, 3)); N[0, 1] = B; N[1, 2] = B; N[0, 2] = 1; report('tri(B,B,1) B=%d' % B, N)
for B in [3, 10, 30]:
    N = np.zeros((4, 4)); N[0, 1] = B; N[1, 2] = B; N[2, 3] = B; N[0, 3] = 1; report('square path B=%d' % B, N)
for B in [3, 10]:
    N = np.zeros((3, 3)); N[0, 1] = 1; N[1, 2] = 1; N[0, 2] = B; report('tri(1,1,B) B=%d' % B, N)
N = np.zeros((3, 3)); N[0, 1] = 1; N[1, 2] = 1; N[0, 2] = 1; report('tri(1,1,1)', N)
