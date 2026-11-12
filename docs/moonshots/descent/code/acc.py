"""Accelerated descent: greedy Descent + extrapolation of periodic runs ("Euclid with division").

A run is periodic if the last p moves (i, j, alpha, eps) repeat the p moves before them. The period acts on the basis
matrix by a fixed integer matrix E (product of the elementary moves). If E is unipotent with (E-I)^2 = 0 (an affine
translation), heights and pairings along further repetitions are polynomials of degree <= 1 resp. <= 2 in the number r of
repetitions, so the admissibility of every move of the pattern for r = 0..m-1 reduces to checks at r = 0, 1, 2, m-1
(pairings) and r = 0, m-1 (heights, linear). We then apply E^m = I + m(E-I) at once.
Every macro-step is a composition of admissible moves gamma_i -> +-s_{gamma_j}(gamma_i), so soundness (Theorem A) and the
correctness at seed orders (Prop descent + Lemma nostuck: the run ends only when no admissible pair exists) are kept."""
import mutation_acyclic as M
import dlib
mp = dlib.mp

def matmul(A, B): return M.mat_mul(A, B)

def elem(n, i, j, al, e):
    E = M.identity(n); E[i] = [0] * n; E[i][i] = e; E[i][j] = -e * al
    return E

def acc_descent(U, Phi, N_cap=10 ** 6, P_max=None, stats=None):
    n = len(U); S = M.sym(U); P_max = P_max or 3 * n
    G = M.identity(n); Hs = list(Phi)
    for i in range(n):
        if Hs[i] < 0: G[i] = [-x for x in G[i]]; Hs[i] = -Hs[i]
    Gs = M.mat_mul(M.mat_mul(G, S), M.transpose(G))
    moves = []; it = 0; single = 0; jumps = 0; jumped_moves = 0
    while it < N_cap:
        best = None
        for i in range(n):
            for j in range(n):
                al = Gs[i][j]
                if i != j and al > 0 and 2 * Hs[i] - al * Hs[j] > 0:
                    x = al * Hs[j]; y = 2 * Hs[i] - x; d = x if y >= x else y
                    if best is None or d > best[3]: best = (i, j, al, d)
        if best is None:
            acute = any(Gs[i][j] > 0 for i in range(n) for j in range(i + 1, n))
            kind = 'stuck' if acute else 'obtuse'; break
        i, j, al, _ = best
        hv = Hs[i] - al * Hs[j]; e = 1 if hv > 0 else -1
        G[i] = [e * (G[i][k] - al * G[j][k]) for k in range(n)]; Hs[i] = e * hv
        for k in range(n):
            if k != i: Gs[i][k] = e * (Gs[i][k] - al * Gs[j][k]); Gs[k][i] = Gs[i][k]
        moves.append((i, j, al, e)); it += 1; single += 1
        # periodic run?
        for p in range(1, P_max + 1):
            if len(moves) < 2 * p or moves[-p:] != moves[-2 * p:-p]: continue
            pat = moves[-p:]
            E = M.identity(n)
            for (a, b, c, d) in pat: E = matmul(elem(n, a, b, c, d), E)
            N = [[E[r][s] - (r == s) for s in range(n)] for r in range(n)]
            if any(any(x for x in row) for row in matmul(N, N)): break
            m = _max_reps(E, N, pat, G, Hs, Gs, n)
            if m >= 2:
                Em = [[(r == s) + m * N[r][s] for s in range(n)] for r in range(n)]
                G = matmul(Em, G); Hs = [sum(Em[r][s] * Hs[s] for s in range(n)) for r in range(n)]
                Gs = matmul(matmul(Em, Gs), M.transpose(Em))
                jumps += 1; jumped_moves += m * p; it += 1
                moves = []
            break
    else:
        kind = 'cap'
    if stats is not None: stats.update(iterations=it, single=single, jumps=jumps, jumped_moves=jumped_moves)
    return kind, G, Hs

def _ok_at(E_r, pat, Hs, Gs, n):
    """heights/pairings at the start of a repetition: H = E_r Hs, Gram = E_r Gs E_r^T; check the pattern is admissible."""
    H = [sum(E_r[a][b] * Hs[b] for b in range(n)) for a in range(n)]
    Gm = matmul(matmul(E_r, Gs), M.transpose(E_r))
    H = list(H); Gm = [row[:] for row in Gm]
    for (i, j, al, e) in pat:
        if Gm[i][j] != al: return False
        hv = H[i] - al * H[j]
        if not (e * hv > 0 and abs(hv) < H[i]): return False
        H[i] = e * hv
        for k in range(n):
            if k != i: Gm[i][k] = e * (Gm[i][k] - al * Gm[j][k]); Gm[k][i] = Gm[i][k]
    return True

def _max_reps(E, N, pat, G, Hs, Gs, n):
    def Er(r): return [[(a == b) + r * N[a][b] for b in range(n)] for a in range(n)]
    for r in (0, 1, 2):
        if not _ok_at(Er(r), pat, Hs, Gs, n): return r
    lo, hi = 2, 4
    while _ok_at(Er(hi), pat, Hs, Gs, n): lo, hi = hi, 2 * hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if _ok_at(Er(mid), pat, Hs, Gs, n): lo = mid
        else: hi = mid
    return lo + 1   # repetitions r = 0..lo are admissible
