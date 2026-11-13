"""accel moonshot library: instances with known seed orders, float (mpmath) greedy and accelerated descents.

Floats are for exploration only; claims rest on the exact versions in xlib.py."""
import sys, random, math, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/descent/code')
import mutation_acyclic as M
import dlib
from fractions import Fraction
import mpmath as mp


def run_path(B0, path):
    return dlib.run_path(B0, path)


def instance(B0, path, grid=True):
    """-> dict(B, C, sigma, sp) for the seed reached from the acyclic B0 (topologically labelled) along path."""
    B, C = run_path(B0, path)
    dlib.set_precision(B, C)
    sig = dlib.seed_order(B0, B, C)
    sp = dlib.Spec(B, sig, grid=grid)
    return dict(B=B, C=C, sigma=sig, sp=sp, B0=B0, path=list(path))


def beta(B):
    return max(abs(x) for r in B for x in r)


# ---------------------------------------------------------------------------------------------------------------- greedy
def greedy_f(U, Phi, N_cap=10 ** 7, trace=False):
    """float mirror of M.descent (max-decrease rule, ties to the first candidate in (i, j) order)."""
    n = len(U); S = M.sym(U)
    G = M.identity(n); Hs = list(Phi); sg = [1] * n
    for i in range(n):
        if Hs[i] < 0: G[i] = [-x for x in G[i]]; Hs[i] = -Hs[i]; sg[i] = -1
    Gs = [[sg[i] * sg[j] * S[i][j] for j in range(n)] for i in range(n)]
    steps = 0; tr = []
    while steps < N_cap:
        best = None
        for i in range(n):
            for j in range(n):
                al = Gs[i][j]
                if i != j and al > 0 and 2 * Hs[i] - al * Hs[j] > 0:
                    x = al * Hs[j]; y = 2 * Hs[i] - x; d = x if y >= x else y
                    if best is None or d > best[3]: best = (i, j, al, d)
        if best is None:
            acute = any(Gs[i][j] > 0 for i in range(n) for j in range(i + 1, n))
            return dict(kind='stuck' if acute else 'obtuse', steps=steps, G=G, H=Hs, trace=tr)
        i, j, al, _ = best
        hv = Hs[i] - al * Hs[j]; e = 1 if hv > 0 else -1
        G[i] = [e * (G[i][k] - al * G[j][k]) for k in range(n)]; Hs[i] = e * hv
        for k in range(n):
            if k != i: Gs[i][k] = e * (Gs[i][k] - al * Gs[j][k]); Gs[k][i] = Gs[i][k]
        steps += 1
        if trace: tr.append((i, j, al, e))
    return dict(kind='cap', steps=steps, G=G, H=Hs, trace=tr)


# ---------------------------------------------------------------------------------------------------------------- acc
def elem(n, i, j, al, e):
    E = M.identity(n); E[i] = [0] * n; E[i][i] = e; E[i][j] = -e * al
    return E


def _apply_pattern(E_r, pat, Hs, Gs, n):
    """state after E_r; returns True iff every move of pat is admissible (same pairing, height decreases, same sign)."""
    H = [sum(E_r[a][b] * Hs[b] for b in range(n)) for a in range(n)]
    Gm = M.mat_mul(M.mat_mul(E_r, Gs), M.transpose(E_r))
    for (i, j, al, e) in pat:
        if Gm[i][j] != al: return False
        hv = H[i] - al * H[j]
        if not (e * hv > 0 and abs(hv) < H[i]): return False
        H[i] = e * hv
        for k in range(n):
            if k != i: Gm[i][k] = e * (Gm[i][k] - al * Gm[j][k]); Gm[k][i] = Gm[i][k]
    return True


def _max_reps(N, pat, Hs, Gs, n):
    def Er(r): return [[(a == b) + r * N[a][b] for b in range(n)] for a in range(n)]
    for r in (0, 1, 2):
        if not _apply_pattern(Er(r), pat, Hs, Gs, n): return r
    lo, hi = 2, 4
    while _apply_pattern(Er(hi), pat, Hs, Gs, n): lo, hi = hi, 2 * hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if _apply_pattern(Er(mid), pat, Hs, Gs, n): lo = mid
        else: hi = mid
    return lo + 1


def acc_f(U, Phi, N_cap=10 ** 6, P_max=None, trace=False, nobreak=True):
    """greedy + extrapolation of periodic runs whose period matrix E has (E - I)^2 = 0 (acc.py, with the option of
    trying all periods p <= P_max instead of stopping at the first repeating one). iterations = single steps + jumps."""
    n = len(U); S = M.sym(U); P_max = P_max or 3 * n
    G = M.identity(n); Hs = list(Phi)
    for i in range(n):
        if Hs[i] < 0: G[i] = [-x for x in G[i]]; Hs[i] = -Hs[i]
    Gs = M.mat_mul(M.mat_mul(G, S), M.transpose(G))
    moves = []; it = 0; single = 0; jumps = 0; jumped = 0; tr = []; nonuni = 0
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
        if trace: tr.append(('s', (i, j, al, e)))
        for p in range(1, P_max + 1):
            if len(moves) < 2 * p or moves[-p:] != moves[-2 * p:-p]: continue
            pat = moves[-p:]
            E = M.identity(n)
            for (a, b, c, d) in pat: E = M.mat_mul(elem(n, a, b, c, d), E)
            N = [[E[r][s] - (r == s) for s in range(n)] for r in range(n)]
            if any(any(x for x in row) for row in M.mat_mul(N, N)):
                nonuni += 1
                if nobreak: continue
                break
            m = _max_reps(N, pat, Hs, Gs, n)
            if m >= 2:
                Em = [[(r == s) + m * N[r][s] for s in range(n)] for r in range(n)]
                G = M.mat_mul(Em, G); Hs = [sum(Em[r][s] * Hs[s] for s in range(n)) for r in range(n)]
                Gs = M.mat_mul(M.mat_mul(Em, Gs), M.transpose(Em))
                jumps += 1; jumped += m * p; it += 1; moves = []
                if trace: tr.append(('j', p, m, tuple(pat)))
            break
    else:
        kind = 'cap'
    return dict(kind=kind, it=it, single=single, jumps=jumps, jumped=jumped, G=G, H=Hs, trace=tr, nonuni=nonuni)


# ---------------------------------------------------------------------------------------------------------------- runs
def phis(sp, svals=None):
    out = []
    for s in (svals if svals is not None else sp.grid[1:]):
        Phi = sp.phi(s)
        if min(abs(x) for x in Phi) < mp.mpf(10) ** (-(mp.mp.dps // 2)): continue
        out.append((s, Phi))
    return out


def rand_acyclic(n, W, rng, p=0.8):
    return dlib.rand_acyclic(n, W, rng, p)


def random_path(n, L, rng, prev=None):
    path = []
    for _ in range(L):
        k = rng.choice([v for v in range(n) if v != prev]); prev = k; path.append(k)
    return path


# ---------------------------------------------------------------------------------------------------------------- O+
class FSpec:
    """float spectral data of an ExactOrder (same normalisation as the solver)."""
    def __init__(self, od, grid=True):
        self.od = od; self.n = od.n; self.U = od.U; self.type = od.type
        if od.type != 'wild': return
        od.R.refine_to(mp.mp.prec + 20)
        self.rho = (mp.mpf(od.R.L) + mp.mpf(od.R.H)) / 2 / mp.mpf(2) ** od.R.k
        self.lp = [dlib.pval(p, self.rho) for p in od.lp]; self.lm = [dlib.pval(p, self.rho) for p in od.lm]
        self.grid = od.grid() if grid else None
    def phi(self, s):
        s = mp.mpf(s.numerator) / s.denominator if isinstance(s, Fraction) else mp.mpf(s)
        return [s * a + b / s for a, b in zip(self.lp, self.lm)]


def select_od(B):
    """the ExactOrder at the selected class O+ (Algorithm SELECT), or (None, reason)."""
    n = len(B)
    lam0 = M.winding_order(B)
    if lam0 is None: return None, 'lambda empty'
    O0 = M.orientation(B, lam0)
    od0 = M.ExactOrder(B, M.linear_extension(n, O0), dominance=False)
    if od0.type != 'wild': return None, od0.type
    s = [od0.R.sign(p) for p in M.perron_vectors(od0)[0]]
    if 0 in s: return None, 'zero'
    O = frozenset(((x, y) if s[x] == s[y] else (y, x)) for (x, y) in O0)
    if M.flip_potential(B, O0, O) is None: return None, 'notinclass'
    od = M.ExactOrder(B, M.linear_extension(n, O), dominance=False)
    if not M.sign_test(od, od.lp): return None, 'fail'
    return od, 'ok'


def select_spec(B, C=None):
    dlib.set_precision(B, C)
    od, why = select_od(B)
    if od is None: return None, why
    return FSpec(od), why


# ---------------------------------------------------------------------------------------------------------------- generators
def kron_pairs(B):
    n = len(B)
    return [(i, j) for i in range(n) for j in range(i + 1, n) if abs(B[i][j]) == 2]


def nested_kronecker(B0, rounds, kmax, rng, mix=0.0):
    """path: repeatedly pick a pair with |b_ij| = 2 in the current quiver and mutate alternately at it k times
    (k uniform in 1..kmax); with probability mix (or if there is no such pair) do one random mutation instead."""
    n = len(B0); B = [r[:] for r in B0]; path = []
    for _ in range(rounds):
        pr = kron_pairs(B)
        if pr and rng.random() >= mix:
            i, j = rng.choice(pr)
            if rng.random() < 0.5: i, j = j, i
            k = rng.randint(1, kmax)
            seq = [i, j] * (k // 2) + ([i] if k % 2 else [])
            if path and seq and seq[0] == path[-1]: seq = seq[1:]
        else:
            seq = [rng.choice([v for v in range(n) if not path or v != path[-1]])]
        for v in seq: B = M.mutate(B, v)
        path += seq
    return path


def affine_cycles(B, maxlen=6):
    """chordless non-oriented cycles with all weights 1 (affine A~ subquivers), as vertex lists."""
    out = []
    for cyc in M.chordless_cycles(B):
        if len(cyc) > maxlen: continue
        k = len(cyc)
        if all(abs(B[cyc[i]][cyc[(i + 1) % k]]) == 1 for i in range(k)):
            st = [B[cyc[i]][cyc[(i + 1) % k]] > 0 for i in range(k)]
            if not all(st) and any(st): out.append(list(cyc))
    return out


def subquiver_coxeter_word(B, S):
    """mutation word: the sources of the full subquiver on S in turn (a topological order of B[S])."""
    rem = list(S); word = []
    while rem:
        v = next(x for x in rem if all(B[y][x] <= 0 for y in rem))
        word.append(v); rem.remove(v)
    return word


def nested_affine(B0, rounds, kmax, rng, mix=0.0):
    """like nested_kronecker, with A~ cycles (Coxeter word of the subquiver, k times) as well as Kronecker pairs."""
    n = len(B0); B = [r[:] for r in B0]; path = []
    for _ in range(rounds):
        opts = [('k', p) for p in kron_pairs(B)] + [('c', c) for c in affine_cycles(B)]
        if opts and rng.random() >= mix:
            t, S = rng.choice(opts); k = rng.randint(1, kmax); seq = []
            X = [r[:] for r in B]
            if t == 'k':
                i, j = S
                if rng.random() < 0.5: i, j = j, i
                seq = [i, j] * (k // 2) + ([i] if k % 2 else [])
                for v in seq: X = M.mutate(X, v)
            else:
                for _ in range(k):
                    w = subquiver_coxeter_word(X, S)
                    for v in w: X = M.mutate(X, v)
                    seq += w
            B = X
        else:
            v = rng.choice([v for v in range(n) if not path or v != path[-1]]); seq = [v]; B = M.mutate(B, v)
        path += seq
    return path
