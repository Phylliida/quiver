"""T3: cross-check candidates.py (B&B on exact Markov formula) against brute force over sum b^2 <= M."""
import sys, time, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/window/code'); sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
from candidates import candidates, det_int, fval, coxpoly

def brute(f):
    n = len(f) - 1; Mv = n - f[n - 1]; pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    pts = [2, -2, 3]; vals = [fval(f, x) for x in pts]; out = set(); b = [0] * len(pairs)
    def rec(k, ss):
        if k == len(pairs):
            Bq = M.from_upper(tuple(b))
            if not M.is_connected(Bq): return
            U = M.companion(Bq, list(range(n)))
            for x, v in zip(pts, vals):
                if det_int([[x * U[i][j] + U[j][i] for j in range(n)] for i in range(n)]) != v: return
            if coxpoly(Bq) == list(f): out.add(M.canonical(Bq))
            return
        w = 0
        while ss + w * w <= Mv:
            b[k] = w; rec(k + 1, ss + w * w); w += 1
        b[k] = 0
    rec(0, 0); return sorted(out)

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1])); n = int(sys.argv[2]); W = int(sys.argv[3]); trials = int(sys.argv[4])
    for t in range(trials):
        while True:
            u = tuple(rng.randint(0, W) if rng.random() < 0.8 else 0 for _ in range(n * (n - 1) // 2))
            if M.is_connected(M.from_upper(u)): break
        f = coxpoly(M.from_upper(u))
        t0 = time.time(); a = candidates(f); t1 = time.time(); b = brute(f); t2 = time.time()
        print(u, 'M', n - f[n - 1], 'bb', len(a), round(t1 - t0, 2), 'brute', len(b), round(t2 - t1, 2), 'OK' if a == b else 'MISMATCH', flush=True)
