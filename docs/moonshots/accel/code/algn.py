"""ALGn: thick/thin accelerated descent (float exploration version; exact version in xalgn.py).

State: basis rows G (e-coordinates), heights Hs > 0, symmetrised Gram Gs = G S G^T.
Macro-moves for a positive pair (big, small) (h_big >= h_small, alpha = Gs[big][small] > 0):
  * alpha = 2 and h_big < 2 h_small (k >= 1 on the affine ray): full pair reduction (division) -> (beta1, beta2);
  * otherwise the single move big <- +-(big - alpha small).
Rule: if some macro-move has gain >= 1/(1-c) (gain = product of old heights / new heights of the moved vectors),
do the best one ("thick"). Otherwise ("c-thin": every positive pair is cross-scale) process bottom-up: take the
positive pair whose big vector has the least height; if the reflector belongs to a reduced affine pair
{small, small2} (pairing -2) of vectors with heights < c h_big, reduce big modulo the infinite dihedral group of the
pair with one translation jump; else do the single move ("thin")."""
import sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
import mpmath as mp


class State:
    def __init__(self, U, Phi):
        n = len(U); self.n = n; self.S = M.sym(U); self.Phi0 = list(Phi)
        self.G = M.identity(n); self.H = list(Phi)
        for i in range(n):
            if self.H[i] < 0: self.G[i] = [-x for x in self.G[i]]; self.H[i] = -self.H[i]
        self.Gs = M.mat_mul(M.mat_mul(self.G, self.S), M.transpose(self.G))

    def pair(self, x, y):
        return self.Gs[x][y]

    def set_row(self, i, v, h):
        """replace row i by v (height h > 0) and update the Gram rows."""
        n = self.n; S = self.S
        Sv = [sum(S[a][b] * v[b] for b in range(n)) for a in range(n)]
        self.G[i] = v; self.H[i] = h
        for k in range(n):
            val = sum(self.G[k][a] * Sv[a] for a in range(n))
            self.Gs[i][k] = val; self.Gs[k][i] = val
        self.Gs[i][i] = 2

    def move(self, i, j):
        """gamma_i <- +-(gamma_i - alpha gamma_j)."""
        al = self.Gs[i][j]; n = self.n
        v = [self.G[i][k] - al * self.G[j][k] for k in range(n)]; hv = self.H[i] - al * self.H[j]
        if hv < 0: v = [-x for x in v]; hv = -hv
        self.set_row(i, v, hv)


def pair_reduction(st, x, y):
    """(x, y) = (a_k, a_{k+1}) on an affine ray (alpha = 2, h_y < 2 h_x): -> (beta1, h1, beta2, h2)."""
    n = st.n
    delta = [st.G[y][k] - st.G[x][k] for k in range(n)]; hd = st.H[y] - st.H[x]
    k = int(mp.floor(st.H[x] / hd))
    b1 = [st.G[x][a] - k * delta[a] for a in range(n)]; h1 = st.H[x] - k * hd
    b2 = [delta[a] - b1[a] for a in range(n)]; h2 = hd - h1
    return b1, h1, b2, h2, k


def reflect(st, v, hv, s):
    """s_{gamma_s}(v) and its height (no sign change)."""
    n = st.n; S = st.S
    p = sum(v[a] * S[a][b] * st.G[s][b] for a in range(n) for b in range(n))
    return [v[a] - p * st.G[s][a] for a in range(n)], hv - p * st.H[s], p


def pairing(st, v, s):
    n = st.n; S = st.S
    return sum(v[a] * S[a][b] * st.G[s][b] for a in range(n) for b in range(n))


def dihedral_jump(st, i, s0, s1):
    """reduce row i alternately by s0, s1 (reduced affine pair, pairing -2) with one translation jump.
    returns the number of equivalent single moves (0 if no full period is admissible)."""
    n = st.n
    def period(v, hv):
        ok = True; out = []
        for s in (s0, s1):
            p = pairing(st, v, s)
            if p <= 0: return None
            v, hv, _ = reflect(st, v, hv, s)
            if hv <= 0: return None
        return v, hv
    v0, h0 = st.G[i], st.H[i]
    r1 = period(v0, h0)
    if r1 is None: return 0
    r2 = period(*r1)
    if r2 is None:
        st.set_row(i, *r1); return 2
    D1 = [r1[0][a] - v0[a] for a in range(n)]; D2 = [r2[0][a] - 2 * r1[0][a] + v0[a] for a in range(n)]
    d1 = r1[1] - h0; d2 = r2[1] - 2 * r1[1] + h0
    def at(r):
        return [v0[a] + r * D1[a] + r * (r - 1) // 2 * D2[a] for a in range(n)], h0 + r * d1 + r * (r - 1) / 2 * d2
    # largest R such that periods 0..R-1 are admissible
    lo, hi = 2, 4
    while period(*at(hi - 1)) is not None: lo, hi = hi, 2 * hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if period(*at(mid - 1)) is not None: lo = mid
        else: hi = mid
    v, hv = at(lo)
    st.set_row(i, v, hv)
    return 2 * lo


def height(st, v):
    return sum(v[k] * st.Phi0[k] for k in range(st.n))


def refl_matrix(st, x):
    """right action v -> v - (v S x^T) x as a matrix R (v -> v R)."""
    n = st.n; Sx = [sum(st.S[a][b] * x[b] for b in range(n)) for a in range(n)]
    return [[(a == b) - Sx[a] * x[b] for b in range(n)] for a in range(n)]


def single_vector_jump(st, i, refl_idx):
    """the last moves on row i used the fixed reflector rows refl_idx (one period, in order). If g = product of the
    reflections is unipotent with (g - I)^3 = 0, jump: v -> v g^R with R maximal such that the periods 0..R-1 are
    admissible (checked at R - 1 only: exploration). -> number of equivalent single moves (0 if no jump)."""
    n = st.n; g = M.identity(n)
    for s in refl_idx: g = M.mat_mul(g, refl_matrix(st, st.G[s]))
    N = [[g[a][b] - (a == b) for b in range(n)] for a in range(n)]
    N2 = M.mat_mul(N, N)
    v0 = st.G[i]
    vN3 = [sum(v0[a] * x for a, x in enumerate(col)) for col in M.transpose(M.mat_mul(N2, N))]
    if any(vN3): return 0          # the orbit v g^r is a polynomial of degree <= 2 in r iff v N^3 = 0
    def at(r):
        return [v0[b] + sum(v0[a] * (r * N[a][b] + r * (r - 1) // 2 * N2[a][b]) for a in range(n)) for b in range(n)]
    def period_ok(v):
        hv = height(st, v)
        for s in refl_idx:
            p = pairing(st, v, s)
            if p <= 0: return False
            v = [v[a] - p * st.G[s][a] for a in range(n)]; h2 = height(st, v)
            if not (0 < h2 < hv): return False
            hv = h2
        return True
    if not period_ok(at(0)) or not period_ok(at(1)): return 0
    lo, hi = 1, 2
    while period_ok(at(hi)): lo, hi = hi, 2 * hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if period_ok(at(mid)): lo = mid
        else: hi = mid
    R = lo + 1
    v = at(R); st.set_row(i, v, height(st, v))
    return R * len(refl_idx)


def algn_f(U, Phi, c=0.5, N_cap=10 ** 5, trace=False, P_max=None):
    st = State(U, Phi); n = st.n
    stats = dict(it=0, thick=0, thin=0, pairred=0, jumps=0, moves_equiv=0)
    tr = []
    thr = 1 / (1 - mp.mpf(c)); P_max = P_max or 2 * n
    hist = []      # consecutive thin moves (big, small) with the reflector rows unchanged
    while stats['it'] < N_cap:
        pos = [(i, j) for i in range(n) for j in range(i + 1, n) if st.Gs[i][j] > 0]
        if not pos:
            stats['kind'] = 'obtuse'; break
        best = None
        for (i, j) in pos:
            big, small = (i, j) if st.H[i] >= st.H[j] else (j, i)
            al = st.Gs[i][j]
            if al == 2 and st.H[big] < 2 * st.H[small]:
                b1, h1, b2, h2, k = pair_reduction(st, small, big)
                gain = st.H[small] * st.H[big] / (h1 * h2)
                cand = (gain, 'pair', small, big, (b1, h1, b2, h2, k))
            else:
                hv = st.H[big] - al * st.H[small]
                if abs(hv) >= st.H[big]:
                    continue        # only possible for alpha = 1 with h_big < 2 h_small... then move small
                gain = st.H[big] / abs(hv)
                cand = (gain, 'move', big, small, al)
            if best is None or cand[0] > best[0]: best = cand
        if best is None:
            # all positive pairs have alpha = 1 and the bigger cannot move: move the smaller (case 2, alpha = 1)
            i, j = pos[0]; big, small = (i, j) if st.H[i] >= st.H[j] else (j, i)
            st.move(small, big); stats['it'] += 1; stats['thin'] += 1; stats['moves_equiv'] += 1
            if trace: tr.append(('a1case2', small, big))
            continue
        if best[0] >= thr:
            hist = []
            stats['it'] += 1; stats['thick'] += 1
            if best[1] == 'pair':
                _, _, x, y, (b1, h1, b2, h2, k) = best
                st.set_row(x, b1, h1); st.set_row(y, b2, h2); stats['pairred'] += 1; stats['moves_equiv'] += 2 * k + 1
                if trace: tr.append(('pair', x, y, k, float(best[0])))
            else:
                st.move(best[2], best[3]); stats['moves_equiv'] += 1
                if trace: tr.append(('thick', best[2], best[3], best[4], float(best[0])))
            continue
        # c-thin: bottom-up
        cands = []
        for (i, j) in pos:
            big, small = (i, j) if st.H[i] >= st.H[j] else (j, i)
            cands.append((st.H[big], big, small))
        cands.sort()
        _, big, small = cands[0]
        jumped = False
        for s2 in range(n):
            if s2 in (big, small): continue
            if st.Gs[small][s2] == -2 and st.H[s2] < c * st.H[big] and st.H[small] < c * st.H[big]:
                me = dihedral_jump(st, big, small, s2)
                if me >= 4:
                    stats['it'] += 1; stats['jumps'] += 1; stats['moves_equiv'] += me; jumped = True
                    if trace: tr.append(('jump', big, small, s2, me))
                    break
                elif me > 0:
                    stats['it'] += me // 2 * 2; stats['thin'] += me; stats['moves_equiv'] += me; jumped = True
                    if trace: tr.append(('thin2', big, small, s2, me))
                    break
        if jumped: hist = []; continue
        st.move(big, small); stats['it'] += 1; stats['thin'] += 1; stats['moves_equiv'] += 1
        if trace: tr.append(('thin', big, small, float(st.H[big])))
        if hist and (hist[-1][0] != big or any(m[0] == small for m in hist)): hist = []
        hist.append((big, small))
        for p in range(1, P_max + 1):
            if len(hist) >= 2 * p and [m[1] for m in hist[-p:]] == [m[1] for m in hist[-2 * p:-p]]:
                me = single_vector_jump(st, big, [m[1] for m in hist[-p:]])
                if me:
                    stats['it'] += 1; stats['jumps'] += 1; stats['moves_equiv'] += me; hist = []
                    if trace: tr.append(('vjump', big, p, me))
                break
    else:
        stats['kind'] = 'cap'
    stats['G'] = st.G; stats['H'] = st.H; stats['trace'] = tr
    return stats
