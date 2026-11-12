"""Numerical check of the dual-basis lemma (L1') used in the proof of Theorem U'.
For seeds t of the cluster pattern of an acyclic B0 (principal coefficients, initial C = I):
  G_t := C_t^{-T} (Nakanishi-Zelevinsky duality), x_k := U0^{-T} g_k = the class sum_i (g_k)_i [P_i]
  (so chi_0(x_k, c_j) = delta_kj, i.e. the c-vectors are the right chi_0-dual basis of the x_k).
Claim (L1'): every x_k is the class of an indecomposable object of mod H v H[1], i.e. x_k is a positive real root
(class of an exceptional module) or x_k = -[P_i] for some i.
We also record which of the alternatives "x_k in Delta^+ u -[P]" / "x_k in -Delta^+ u [P]" holds (sign convention).
Then for wild B0 we check the full chain used in the proof of Theorem U': with O_t the seed class,
z^{O_t,+}_k / p(x_k) and z^{O_t,-}_k / q(x_k) are constant in k (float)."""
import sys, random, json
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
import mpmath as mp
mp.mp.dps = 50

def run(n, trials, maxlen, seed):
    rnd = random.Random(seed); stats = dict(seeds=0, ok_conv1=0, ok_conv2=0, bad=0, zratio_ok=0, zratio_bad=0, wild=0)
    bad = []
    for tr in range(trials):
        while True:
            u = [rnd.choice([0, 1, 1, 2, 3]) for _ in range(n * (n - 1) // 2)]
            B0 = M.from_upper(tuple(u))
            if M.is_connected(B0): break
        U0 = M.companion(B0, tuple(range(n))); S0 = M.sym(U0)
        U0iT = M.transpose(M.inv_unitri(U0))
        P = [[U0iT[i][j] for i in range(n)] for j in range(n)]  # P[j] = class of P_j = U0^{-T} e_j
        B, C = [r[:] for r in B0], M.identity(n)
        # spectral data of Phi for p, q (float)
        Um = mp.matrix(U0); Phi = -mp.inverse(Um) * Um.T
        try: ev, ER = mp.eig(Phi)
        except Exception: continue
        k = max(range(n), key=lambda i: abs(ev[i])); rho = ev[k]
        wild = abs(mp.im(rho)) < 1e-30 and mp.re(rho) > 1 + 1e-20
        if wild:
            rho = mp.re(rho)
            # y^- : Phi y = rho^{-1} y ; p(x) = -chi_0(y^-, x), q(x) = -chi_0(y^+, x)
            def kervec(A):
                Uu, Ss, V = mp.svd_r(A); return [V[n - 1, j] for j in range(n)]
            ym = kervec(Phi - mp.eye(n) / rho); yp = kervec(Phi - mp.eye(n) * rho)
            if sum(ym) < 0: ym = [-x for x in ym]
            if sum(yp) < 0: yp = [-x for x in yp]
            chi = lambda a, b: sum(a[i] * U0[i][j] * b[j] for i in range(n) for j in range(n))
            pf = lambda x: -chi(ym, x); qf = lambda x: -chi(yp, x)
        for step in range(rnd.randint(1, maxlen)):
            B, C = M.extended_mutate(B, C, rnd.randrange(n))
            Ci = M.int_inverse(C); G = M.transpose(Ci)      # G = C^{-T}
            stats['seeds'] += 1
            xs = [[sum(U0iT[i][j] * G[j][kk] for j in range(n)) for i in range(n)] for kk in range(n)]
            c1 = all((all(v >= 0 for v in x) and M.is_real_root(x, S0)) or any(x == [-v for v in P[j]] for j in range(n)) for x in xs)
            c2 = all((all(v <= 0 for v in x) and M.is_real_root(x, S0)) or any(x == P[j] for j in range(n)) for x in xs)
            stats['ok_conv1'] += c1; stats['ok_conv2'] += c2
            if not (c1 or c2):
                stats['bad'] += 1
                if len(bad) < 5: bad.append(dict(B0=u, C=C, xs=xs))
            if wild and M.is_connected(B) and n >= 3:
                stats['wild'] += 1
                cv = [[C[i][j] for i in range(n)] for j in range(n)]   # c-vectors (columns)
                # seed order: topological order of the Gram matrix (chi_0(c_a, c_b)) upper unitriangular
                Gr = [[chi(cv[a], cv[b]) for b in range(n)] for a in range(n)]
                order = M.tri_order(Gr)
                if order is None: continue
                X = [[Gr[order[a]][order[b]] for b in range(n)] for a in range(n)]
                Xm = mp.matrix(X)
                for tag, t, f in (('+', rho, pf), ('-', 1 / rho, qf)):
                    z = kervec(Xm + t * Xm.T)               # position coordinates
                    vals = [f(xs[order[a]]) for a in range(n)]
                    rat = [z[a] / vals[a] for a in range(n)]
                    okr = max(abs(r - rat[0]) for r in rat) < 1e-20 * max(1, abs(rat[0]))
                    stats['zratio_ok' if okr else 'zratio_bad'] += 1
    return stats, bad

if __name__ == '__main__':
    tot = {}
    for n in [int(a) for a in sys.argv[1:]] or (3, 4, 5, 6):
        st, bad = run(n, 60, 8, 1000 + n)
        print(n, st, flush=True)
        for b in bad[:2]: print('  BAD', b)
