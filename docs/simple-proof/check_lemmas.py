"""Numerical sanity checks for the lemmas of writeup/simple-decidability.tex.

Conventions: B0 upper labelled (b_ij >= 0 for i < j, b_ij arrows i -> j), U0 = I - N with
N_ij = b_ij for i < j, chi(x, y) = x^T U0 y, A = U0 + U0^T, Phi = -U0^{-1} U0^T,
y+ (Phi y+ = rho y+) and y- (Phi y- = y-/rho) positive, p = -chi(y-, .), q = -chi(y+, .),
r = y-/y+, f_k(u) = u q(e_k) - p(e_k).
"""
import itertools, random, sys
import numpy as np

def mutate(B, k):
    n = len(B)
    return [[-B[i][j] if k in (i, j) else
             B[i][j] + max(B[i][k], 0) * max(B[k][j], 0) - max(-B[i][k], 0) * max(-B[k][j], 0)
             for j in range(n)] for i in range(n)]

def seed_mutate(B, C, k):
    n = len(B)
    C2 = [[-C[i][j] if j == k else
           C[i][j] + max(C[i][k], 0) * max(B[k][j], 0) - max(-C[i][k], 0) * max(-B[k][j], 0)
           for j in range(n)] for i in range(n)]
    return mutate(B, k), C2

def euler(B):
    n = len(B)
    return np.array([[1 if i == j else (-B[i][j] if i < j else 0) for j in range(n)]
                     for i in range(n)], dtype=object)

def inv_unitri(U):
    n = len(U)
    X = np.zeros((n, n), dtype=object)
    for j in range(n):
        e = [int(i == j) for i in range(n)]
        x = [0] * n
        for i in reversed(range(n)):
            x[i] = e[i] - sum(U[i][k] * x[k] for k in range(i + 1, n))
        for i in range(n):
            X[i][j] = x[i]
    return X

def coxeter(U):
    return -inv_unitri(U).dot(U.T)

def refl(A, v):
    v = np.array(v, dtype=object)
    n = len(v)
    vA = v.dot(A)
    return np.array([[int(i == j) - v[i] * vA[j] for j in range(n)] for i in range(n)], dtype=object)

def is_root(A, v):
    n = len(v)
    v = list(v)
    if all(x <= 0 for x in v): v = [-x for x in v]
    if min(v) < 0: return False
    while sum(v) >= 1:
        if v.count(1) == 1 and v.count(0) == n - 1: return True
        Av = [sum(A[i][j] * v[j] for j in range(n)) for i in range(n)]
        i = next((i for i in range(n) if Av[i] > 0), None)
        if i is None: return False
        v[i] -= Av[i]
    return False

def relabel_upper(B):
    """Topological relabelling of an acyclic quiver; returns (B', order)."""
    n = len(B)
    order, left = [], set(range(n))
    while left:
        s = next(i for i in sorted(left) if all(B[j][i] <= 0 for j in left))  # source in left
        order.append(s); left.remove(s)
    return [[B[order[i]][order[j]] for j in range(n)] for i in range(n)], order

def is_acyclic(B):
    n = len(B); left = set(range(n))
    while left:
        s = next((i for i in left if all(B[j][i] <= 0 for j in left)), None)
        if s is None: return False
        left.remove(s)
    return True

def connected(B):
    n = len(B); seen = {0}; st = [0]
    while st:
        i = st.pop()
        for j in range(n):
            if B[i][j] != 0 and j not in seen: seen.add(j); st.append(j)
    return len(seen) == n

def perron(B):
    """rho, y+, y- for an upper labelled acyclic quiver (floats); None if not wild."""
    U = euler(B); P = np.array(coxeter(U), dtype=float)
    ev, V = np.linalg.eig(P)
    i = int(np.argmax(abs(ev)))
    rho = ev[i].real
    if abs(ev[i]) < 1 + 1e-9 or abs(ev[i].imag) > 1e-9: return None
    yp = V[:, i].real; yp = yp / yp[np.argmax(abs(yp))]
    evi, Vi = np.linalg.eig(np.linalg.inv(P))
    k = int(np.argmin(abs(evi - rho)))
    ym = Vi[:, k].real; ym = ym / ym[np.argmax(abs(ym))]
    return rho, yp, ym

def rand_quiver(n, w):
    while True:
        B = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                b = random.choice([0] * 2 + list(range(1, w + 1)))
                B[i][j], B[j][i] = b, -b
        A = np.array([[2 if i == j else -abs(B[i][j]) for j in range(n)] for i in range(n)], float)
        if connected(B) and np.linalg.eigvalsh(A).min() < -1e-7 and perron(B) is not None:
            return B

def run(trials, n, w, seed=1):
    random.seed(seed)
    stats = dict(arrow=0, arrow_fail=0, refl=0, refl_fail=0, slope_steps_max=0, chamber=0,
                 chamber_fail=0, seeds=0, order_missing=0, unitri_fail=0, cert=0, cert_fail=0,
                 bound_fail=0, D_fail=0, maxratio=0.0)
    for _ in range(trials):
        Q = rand_quiver(n, w)
        rho, yp, ym = perron(Q)
        assert (yp > 0).all() and (ym > 0).all()
        r = ym / yp
        # L6 arrow inequality
        for i in range(n):
            for j in range(i + 1, n):
                if Q[i][j] > 0:
                    stats['arrow'] += 1
                    if not (r[i] < r[j] < rho ** 2 * r[i]): stats['arrow_fail'] += 1
        # L8/L9: source reflections until slope reference
        steps = 0
        while r.max() >= rho ** 2 * r.min() * (1 - 1e-12):
            m = int(np.argmin(r))
            assert all(Q[i][m] <= 0 for i in range(n)), "minimum is not a source"
            Q2 = mutate(Q, m)
            Q2u, order = relabel_upper(Q2)
            rho2, yp2, ym2 = perron(Q2u)
            r2 = np.zeros(n)
            for a, v in enumerate(order): r2[v] = ym2[a] / yp2[a]
            pred = r.copy(); pred[m] *= rho ** 2
            ratio = r2 / pred
            stats['refl'] += 1
            if abs(rho2 - rho) > 1e-7 or ratio.max() / ratio.min() > 1 + 1e-7:
                stats['refl_fail'] += 1
            # continue in the new labelling
            Q, r = Q2u, np.array([r2[v] for v in order])
            yp, ym = yp2, ym2
            steps += 1
            assert steps <= n * (n - 1), "too many source steps"
        stats['slope_steps_max'] = max(stats['slope_steps_max'], steps)
        # L10: chamber at a slope reference
        U0 = euler(Q); U0f = np.array(U0, dtype=float); Phi = coxeter(U0)
        p = lambda x: -ym.dot(U0f).dot(x)
        q = lambda x: -yp.dot(U0f).dot(x)
        E = np.eye(n)
        lo = max(p(np.linalg.solve(U0f.T, E[i])) / q(np.linalg.solve(U0f.T, E[i])) for i in range(n))
        hi = rho ** 2 * min(p(np.linalg.solve(U0f.T, E[i])) / q(np.linalg.solve(U0f.T, E[i])) for i in range(n))
        assert lo < hi
        u = (lo + hi) / 2
        f = [u * q(E[k]) - p(E[k]) for k in range(n)]
        stats['chamber'] += 1
        if min(f) <= 0: stats['chamber_fail'] += 1; continue
        h = min(f)
        A = U0 + U0.T
        # seeds of Q
        for _s in range(6):
            Bt, C = [row[:] for row in Q], [[int(i == j) for j in range(n)] for i in range(n)]
            for k in [random.randrange(n) for _ in range(random.randint(1, 9))]:
                Bt, C = seed_mutate(Bt, C, k)
            if max(abs(b) for row in Bt for b in row) > 10 ** 4: continue  # floats would break
            x = [tuple(C[i][a] for i in range(n)) for a in range(n)]
            stats['seeds'] += 1
            found = None
            for perm in itertools.permutations(range(n)):
                xs = [x[a] for a in perm]
                pos = [min(v) >= 0 for v in xs]
                if pos != sorted(pos, reverse=True): continue
                P = np.eye(n, dtype=int).astype(object)
                for v in xs: P = P.dot(refl(A, v))
                if (P == Phi).all(): found = perm; break
            if found is None: stats['order_missing'] += 1; continue
            L = np.array([[x[a][i] for a in found] for i in range(n)], dtype=object)
            U = L.T.dot(U0).dot(L)
            Uexp = np.array([[1 if a == b else (-Bt[found[a]][found[b]] if a < b else 0)
                              for b in range(n)] for a in range(n)], dtype=object)
            if not (U == Uexp).all(): stats['unitri_fail'] += 1; continue
            # L12
            cU = np.array(coxeter(U), dtype=float); Uf = np.array(U, dtype=float)
            ev, V = np.linalg.eig(cU)
            vp = V[:, int(np.argmin(abs(ev - rho)))].real
            vm = V[:, int(np.argmin(abs(ev - 1 / rho)))].real
            chi_mp = ym.dot(U0f).dot(yp)
            Pv, Qv = Uf.T.dot(vm), Uf.T.dot(vp)
            G = np.sqrt(u * abs(chi_mp) * abs(Pv).max() * abs(Qv).max() / abs(vm.dot(Uf).dot(vp)))
            rhoD = rho * max(np.sqrt(max(abs(Qv).max() / abs(Qv[a]), abs(Pv).max() / abs(Pv[a])))
                             for a in range(n))
            X = 2 * G * rhoD / h
            xs = [np.array(x[a], dtype=object) for a in found]
            pa = np.array([p(np.array(v, dtype=float)) for v in xs])
            qa = np.array([q(np.array(v, dtype=float)) for v in xs])
            sstar = 0.5 * np.log(u * abs(qa).max() / abs(pa).max()) / np.log(rho)
            Phi_inv = -inv_unitri(U0).T.dot(U0)
            assert (Phi_inv.dot(Phi) == np.eye(n, dtype=int)).all()
            def shift(v, j):
                M = Phi if j > 0 else Phi_inv
                for _ in range(abs(j)): v = M.dot(v)
                return v
            def pattern(j): return tuple(min(shift(v, j)) >= 0 for v in xs)
            p0 = pattern(0)
            J = [0]
            jj = 1
            while pattern(jj) == p0 and jj < 40: J.append(jj); jj += 1
            jj = -1
            while pattern(jj) == p0 and jj > -40: J.append(jj); jj -= 1
            j = min(J, key=lambda t: abs(t - sstar))
            if abs(j - sstar) > np.log(rhoD) / np.log(rho) + 1e-9: stats['D_fail'] += 1
            rs = [shift(v, j) for v in xs]
            ok = all(is_root(A, v) for v in rs)
            pos = [min(v) >= 0 for v in rs]
            ok &= pos == sorted(pos, reverse=True)
            ok &= all(not (pos[a] == pos[b]) or rs[a].dot(A).dot(rs[b]) <= 0
                      for a in range(n) for b in range(n) if a != b)
            P = np.eye(n, dtype=int).astype(object)
            for v in rs: P = P.dot(refl(A, v))
            ok &= (P == Phi).all()
            Qo = np.array(Q, dtype=object)
            ok &= all(Bt[found[a]][found[b]] == rs[a].dot(Qo).dot(rs[b]) for a in range(n) for b in range(n))
            stats['cert'] += 1
            if not ok: stats['cert_fail'] += 1
            l1 = max(sum(abs(t) for t in v) for v in rs)
            if l1 > X * (1 + 1e-9): stats['bound_fail'] += 1
            stats['maxratio'] = max(stats['maxratio'], l1 / X)
    return stats

if __name__ == '__main__':
    for n, w in [(3, 3), (4, 2), (4, 3), (5, 2)]:
        print(n, w, run(int(sys.argv[1]) if len(sys.argv) > 1 else 60, n, w), flush=True)
