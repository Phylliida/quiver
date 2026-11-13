"""Drop-in replacement for mutation_acyclic.descent_gen at the selected class: the exact accelerated descent ACCEL
(thick/thin, xalgn.py), robust at non-frames (NO inputs): returns 'stuck' if some positive pair exists but no
macro-move lowers a height, 'zero' on an exactly zero height, 'cap' on the step or entry cap.

Protocol (same as descent_gen): generator yielding after every `chunk` macro-steps; returns (kind, G).
Every macro-step is a composition of moves gamma_i -> +-s_{gamma_j}(gamma_i) that lowers heights, so
Theorem A, Lemma R1 (obtuse ends are slice chambers), Corollary R2 and the depth cap of Theorem 6.20 apply unchanged:
each underlying move is a Lemma F move or a Lemma R move (never case 2 with alpha = 1), so the number of macro-steps
is at most the number of moves, which is at most sum dp(w_a) - n (the cap N'_* stays valid)."""
import sys, functools
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/accel/code')
import mutation_acyclic as M
import xalgn
from xalgn import psub, pscale, pmul


def accel_gen(od, s, N_cap, E_cap, chunk, P_max=None):
    st = xalgn.XState(od, s); n = st.n; R = st.R
    if st.zero: return 'zero', st.G
    steps = 0; hist = []; P_max = P_max or 2 * n
    def big_entry(v): return max(abs(x) for x in v) > E_cap
    while steps < N_cap:
        pos = [(i, j) for i in range(n) for j in range(i + 1, n) if st.Gs[i][j] > 0]
        if not pos: return 'obtuse', st.G
        best = None; valid = []                      # valid: (big, small, v, hv) single moves that lower a height
        for (i, j) in pos:
            big, small = (i, j) if st.lt(st.H[j], st.H[i]) else (j, i)
            al = st.Gs[i][j]
            if al == 2 and st.lt(st.H[big], pscale(st.H[small], 2)):
                hd = psub(st.H[big], st.H[small]); k = xalgn.floor_ratio(st, st.H[small], hd)
                delta = [st.G[big][a] - st.G[small][a] for a in range(n)]
                b1 = [st.G[small][a] - k * delta[a] for a in range(n)]; h1 = psub(st.H[small], pscale(hd, k))
                b2 = [delta[a] - b1[a] for a in range(n)]; h2 = psub(hd, h1)
                if st.sgn(h1) == 0 or st.sgn(h2) == 0: return 'zero', st.G
                cand = (R.reduce(pmul(st.H[small], st.H[big])), R.reduce(pmul(h1, h2)), 'pair', (small, big, b1, h1, b2, h2))
            else:
                cand = None
                for (y, x) in ((big, small), (small, big)):
                    v, hv = st.move_vec(y, x); sg = st.sgn(hv)
                    if sg == 0: return 'zero', st.G
                    if sg < 0: v = [-t for t in v]; hv = pscale(hv, -1)
                    if st.lt(hv, st.H[y]):
                        cand = (st.H[y], hv, 'move', (y, x, v, hv)); valid.append((y, x, v, hv)); break
                if cand is None: continue
            if best is None or st.sgn(psub(R.reduce(pmul(cand[0], best[1])), R.reduce(pmul(best[0], cand[1])))) > 0:
                best = cand
        if best is None: return 'stuck', st.G
        if st.sgn(psub(best[0], pscale(best[1], 2))) >= 0 or not valid:          # THICK (or only pair moves)
            hist = []
            if best[2] == 'pair':
                x, y, b1, h1, b2, h2 = best[3]; st.set_row(x, b1, h1); st.set_row(y, b2, h2)
                if big_entry(b1) or big_entry(b2): return 'cap', st.G
            else:
                y, x, v, hv = best[3]; st.set_row(y, v, hv)
                if big_entry(v): return 'cap', st.G
        else:                                                                     # THIN: bottom-up
            def cmp(a, b):
                if a[0] == b[0]: return 0
                return -1 if st.lt(st.H[a[0]], st.H[b[0]]) else 1
            valid.sort(key=functools.cmp_to_key(cmp))
            y, x, v, hv = valid[0]; done = False
            for s2 in range(n):
                if s2 in (x, y) or st.Gs[x][s2] != -2: continue
                if not (st.lt(st.H[s2], st.H[y]) and st.lt(st.H[x], st.H[y])): continue
                try:
                    J = xalgn.dihedral_jump(st, y, x, s2)
                except AssertionError:
                    J = 0
                if J: done = True; hist = []; break
            if not done:
                st.set_row(y, v, hv)
                if hist and (hist[-1][0] != y or any(m_[0] == x for m_ in hist)): hist = []
                hist.append((y, x))
                for p_ in range(1, P_max + 1):
                    if len(hist) >= 2 * p_ and [m_[1] for m_ in hist[-p_:]] == [m_[1] for m_ in hist[-2 * p_:-p_]]:
                        if xalgn.single_vector_jump(st, y, [m_[1] for m_ in hist[-p_:]]): hist = []
                        break
            if big_entry(st.G[y]): return 'cap', st.G
        steps += 1
        if chunk and steps % chunk == 0: yield steps
    return 'cap', st.G


def patch():
    """monkeypatch the solver: the descents at the selected class use ACCEL."""
    M.descent_gen = accel_gen
