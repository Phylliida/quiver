"""Elementary affine macro (prover round 13, prover-logs/prover-logs-12.txt lines 246-332), exact arithmetic.

Game (PROVER-PROMPT-AFFINE-MACRO.md): integer symmetric GCM A (r x r), positions p in Z^r, height H > 0, node heights
h_i > 0 (ints or Fractions).  Firing i allowed iff p_i > 0 and H - p_i h_i > 0; p_j -> p_j - a_ji p_i, H -> H - p_i h_i.
T-position: all p <= 0 ('dom'), or some p_s > 0 with p_s h_s >= H ('T').
Affine macro on C (A_C connected, PSD, corank 1): the final state of some allowed play inside C stopped at its first
T-position (tested over all r nodes) or when no C-node is positive ('exhaust').

Conventions (C-local indices 0..n-1):
  * vectors x in Z^n (coefficients on e_i), form (x,y) = x^T A_C y, s_i x = x - (x,e_i) e_i.
  * a word [w1,...,wk] is the vector map s_w1 o ... o s_wk.  Its matrix W = S_w1 ... S_wk with S_i = I - E_i A_C acts on
    column vectors from the left and on functionals (row vectors) from the right: q o w = q W.  Playing w1, w2, ...
    from the functional q is q -> q o s_w1 o s_w2 ...; the k-th fired value is q((s_w1...s_w(k-1)) e_wk).
  * extended action ('per-node registers'): (q, F) -> (q S_i, F + q_i e_i), i.e. the 2n x 2n matrix [[S_i, E_i],[0,I]];
    an element is stored as the pair (S, R) and composes as (S1,R1)(S2,R2) = (S1 S2, S1 R2 + R1).  Applied to the
    actual C-positions p_C: new p_C = p_C S, fired totals F = p_C R; outside positions p_j - sum_i a_{j,C_i} F_i and
    height H - sum_i F_i h_{C_i}.
  * the tie convention 'sort q - eps*beta': node i is positive iff q_i > 0, or q_i == 0 and beta_i < 0.
"""
from fractions import Fraction as Fr
from math import gcd


def ibits(x):
    if isinstance(x, int):
        return abs(x).bit_length()
    return max(abs(x.numerator).bit_length(), x.denominator.bit_length())


def maxbits_mat(*mats):
    m = 0
    for M in mats:
        for row in M:
            for x in row:
                b = ibits(x)
                if b > m:
                    m = b
    return m


def maxbits_vec(*vecs):
    m = 0
    for v in vecs:
        for x in v:
            b = ibits(x)
            if b > m:
                m = b
    return m


class Ops:
    """operation counters and maximal bit sizes."""

    def __init__(self):
        self.c = {}
        self.maxbits = {}

    def add(self, k, v=1):
        self.c[k] = self.c.get(k, 0) + v

    def mx(self, k, v):
        if v > self.c.get(k, 0):
            self.c[k] = v

    def bits(self, k, b):
        if b > self.maxbits.get(k, 0):
            self.maxbits[k] = b


def kernel_vector(M):
    """primitive positive integer kernel vector of an integer matrix of corank 1."""
    n = len(M)
    rows = [[Fr(x) for x in row] for row in M]
    piv = []
    r = 0
    for c in range(n):
        pr = next((i for i in range(r, n) if rows[i][c] != 0), None)
        if pr is None:
            continue
        rows[r], rows[pr] = rows[pr], rows[r]
        pv = rows[r][c]
        rows[r] = [x / pv for x in rows[r]]
        for i in range(n):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        piv.append(c)
        r += 1
    free = [c for c in range(n) if c not in piv]
    if len(free) != 1:
        raise ValueError('corank %d != 1' % len(free))
    f = free[0]
    x = [Fr(0)] * n
    x[f] = Fr(1)
    for i, c in enumerate(piv):
        x[c] = -rows[i][f]
    L = 1
    for v in x:
        L = L * v.denominator // gcd(L, v.denominator)
    xi = [int(v * L) for v in x]
    g = 0
    for v in xi:
        g = gcd(g, v)
    xi = [v // g for v in xi]
    if sum(xi) < 0:
        xi = [-v for v in xi]
    return xi


def solve_square(M, rhs):
    """x with x M = rhs (row-vector convention), M square invertible (Fractions)."""
    n = len(M)
    # transpose system: M^T x^T = rhs^T
    aug = [[Fr(M[j][i]) for j in range(n)] + [Fr(rhs[i])] for i in range(n)]
    for c in range(n):
        pr = next(i for i in range(c, n) if aug[i][c] != 0)
        aug[c], aug[pr] = aug[pr], aug[c]
        pv = aug[c][c]
        aug[c] = [x / pv for x in aug[c]]
        for i in range(n):
            if i != c and aug[i][c] != 0:
                f = aug[i][c]
                aug[i] = [a - f * b for a, b in zip(aug[i], aug[c])]
    return [aug[i][n] for i in range(n)]


class AffineComponent:
    """Precomputation (root images mod delta, shear words) + random access + the macro, for one affine C."""

    def __init__(self, A, C, power='matrix', check=True):
        self.A = A
        self.r = len(A)
        self.C = sorted(C)
        self.n = n = len(self.C)
        Cs = set(self.C)
        self.out = [j for j in range(self.r) if j not in Cs]
        self.AC = [[A[i][j] for j in self.C] for i in self.C]
        self.delta = kernel_vector(self.AC)
        if not all(x > 0 for x in self.delta):
            raise ValueError('delta not positive: not affine connected')
        self.power = power
        self.check = check
        self.ops = Ops()
        self._roots()
        self._shears()

    # ------------------------------------------------------------------------------------------- basic linear algebra
    def pair_e(self, z, i):
        """(z, e_i)"""
        AC = self.AC
        return sum(z[k] * AC[k][i] for k in range(self.n) if z[k])

    def refl_vec(self, z, i):
        z2 = list(z)
        z2[i] -= self.pair_e(z, i)
        return tuple(z2)

    def key(self, z):
        d = self.delta
        d0 = d[0]
        z0 = z[0]
        return tuple(d0 * z[i] - z0 * d[i] for i in range(self.n))

    def ident(self):
        n = self.n
        return ([[int(i == j) for j in range(n)] for i in range(n)], [[0] * n for _ in range(n)])

    def letter(self, elem, i):
        """elem * X_i  (append letter i on the right): (S S_i, S E_i + R)."""
        S, R = elem
        AC = self.AC
        n = self.n
        coli = [S[a][i] for a in range(n)]
        Ai = AC[i]
        S2 = [row[:] for row in S]
        R2 = [row[:] for row in R]
        for a in range(n):
            ca = coli[a]
            if ca:
                Sa = S2[a]
                for b in range(n):
                    if Ai[b]:
                        Sa[b] -= ca * Ai[b]
                R2[a][i] += ca
        self.ops.add('letter')
        self.ops.add('mult', 2 * n * n)
        return (S2, R2)

    def compose(self, X, Y):
        S1, R1 = X
        S2, R2 = Y
        n = self.n
        S = [[sum(S1[a][k] * S2[k][b] for k in range(n)) for b in range(n)] for a in range(n)]
        R = [[sum(S1[a][k] * R2[k][b] for k in range(n)) + R1[a][b] for b in range(n)] for a in range(n)]
        self.ops.add('compose')
        self.ops.add('mult', 2 * n ** 3)
        return (S, R)

    def elem_of_word(self, word):
        e = self.ident()
        for i in word:
            e = self.letter(e, i)
        return e

    def rowmul(self, q, S):
        n = self.n
        return [sum(q[k] * S[k][b] for k in range(n)) for b in range(n)]

    def fire_row(self, q, i):
        """q S_i : (q S_i)_j = q_j - q_i a_ij"""
        qi = q[i]
        Ai = self.AC[i]
        return [q[j] - qi * Ai[j] if Ai[j] else q[j] for j in range(self.n)]

    # ------------------------------------------------------------------------------------- root images modulo delta
    def _roots(self):
        """BFS from the simple vectors over images in Z^n / R delta.  lifts[k] = (z, word, a) with z = word(e_a).
        Records discrepancies: a search lift, a one-step neighbour or a simple vector with the same image as a
        stored lift but a different vector (they differ by a nonzero integer multiple of delta)."""
        n = self.n
        self.lifts = []
        idx = {}
        disc = []
        maxc = 0

        def consider(z, word, a):
            k = self.key(z)
            if k in idx:
                z0 = self.lifts[idx[k]][0]
                diff = [z[i] - z0[i] for i in range(n)]
                kk = Fr(diff[0], self.delta[0])
                assert all(diff[i] == kk * self.delta[i] for i in range(n))
                assert kk.denominator == 1, 'non-integer lift difference'
                if kk != 0:
                    disc.append((idx[k], (z, word, a), int(kk)))
                return
            idx[k] = len(self.lifts)
            self.lifts.append((z, word, a))

        for a in range(n):
            consider(tuple(int(i == a) for i in range(n)), [], a)
        head = 0
        while head < len(self.lifts):
            z, word, a = self.lifts[head]
            head += 1
            maxc = max(maxc, max(abs(x) for x in z))
            for i in range(n):
                consider(self.refl_vec(z, i), [i] + word, a)
            if len(self.lifts) > 10 ** 5:
                raise AssertionError('root image list too large')
        self.M = len(self.lifts)
        self.lift_maxcoord = maxc
        self.idx = idx
        if not disc:
            raise AssertionError('no discrepant lift (contradicts the prover lemma)')
        self.disc = disc
        if self.check:
            for z, word, a in self.lifts:
                e = tuple(int(i == a) for i in range(n))
                for i in reversed(word):
                    e = self.refl_vec(e, i)
                assert e == z
            assert maxc <= 1 + 2 * self.M

    # ------------------------------------------------------------------------------------------------ shear words
    def _shears(self):
        n = self.n
        iu, (z2, w2, a2), k = self.disc[0]
        zu, wu, au = self.lifts[iu]
        self.k = k

        def refl(w, a):
            return w + [a] + w[::-1]
        W = refl(wu, au) + refl(w2, a2)                 # s_u o s_{u'},  u' = u + k delta:  x -> x - k(u,x) delta
        self.Wshear = W
        # orbit of u modulo delta; pick n-1 independent images
        rows, words, red = [], [], []
        seen = {self.key(zu)}
        queue = [(zu, [])]
        head = 0
        while head < len(queue) and len(rows) < n - 1:
            z, g = queue[head]
            head += 1
            d = [k * self.pair_e(z, i) for i in range(n)]
            # incremental independence test (row reduction over Q)
            x = [Fr(v) for v in d]
            for (pc, rr) in red:
                if x[pc] != 0:
                    f = x[pc] / rr[pc]
                    x = [a - f * b for a, b in zip(x, rr)]
            pc = next((i for i in range(n) if x[i] != 0), None)
            if pc is not None:
                red.append((pc, x))
                rows.append(d)
                words.append(g)
            for i in range(n):
                z3 = self.refl_vec(z, i)
                kk = self.key(z3)
                if kk not in seen:
                    seen.add(kk)
                    queue.append((z3, [i] + g))
        assert len(rows) == n - 1, 'shear images do not span'
        self.d = rows
        self.Twords = [g + W + g[::-1] for g in words]
        self.T = [self.elem_of_word(w) for w in self.Twords]          # q S_T = q - q(delta) d_j
        self.Tinv = [self.elem_of_word(w[::-1]) for w in self.Twords]
        dl = self.delta
        for j in range(n - 1):
            S = self.T[j][0]
            for a in range(n):
                for b in range(n):
                    assert S[a][b] == int(a == b) - dl[a] * rows[j][b], 'shear formula fails'
        # columns J with D[:,J] invertible, for the basis solve
        J = []
        red = []
        for c in range(n):
            col = [Fr(rows[j][c]) for j in range(n - 1)]
            x = col[:]
            for (pc, rr) in red:
                if x[pc] != 0:
                    f = x[pc] / rr[pc]
                    x = [a - f * b for a, b in zip(x, rr)]
            pc = next((i for i in range(n - 1) if x[i] != 0), None)
            if pc is not None:
                red.append((pc, x))
                J.append(c)
            if len(J) == n - 1:
                break
        self.J = J
        self.DJ = [[rows[j][c] for c in J] for j in range(n - 1)]
        self.shear_wordlen = max(len(w) for w in self.Twords)

    def basis_coeffs(self, z):
        """c with sum_j c_j d_j = z for a functional z killing delta."""
        c = solve_square(self.DJ, [z[cc] for cc in self.J])
        if self.check:
            n = self.n
            for b in range(n):
                assert sum(c[j] * self.d[j][b] for j in range(n - 1)) == z[b], 'not in the span of d_j'
        return c

    # ---------------------------------------------------------------------------------------------- powering
    def power_elem(self, X, m, j=None, sign=1):
        """X^m, m >= 0, by repeated squaring on the extended action (prover), or the closed quadratic formula."""
        if m == 0:
            return self.ident()
        if self.power == 'closed':
            n = self.n
            dl = self.delta
            dj = [sign * v for v in self.d[j]]        # S_X = I - delta (x) dj
            S1, R1 = X
            dR = [sum(dj[k] * R1[k][b] for k in range(n)) for b in range(n)]
            c2 = m * (m - 1) // 2
            S = [[int(a == b) - m * dl[a] * dj[b] for b in range(n)] for a in range(n)]
            R = [[m * R1[a][b] - c2 * dl[a] * dR[b] for b in range(n)] for a in range(n)]
            self.ops.add('mult', 4 * n * n)
            return (S, R)
        res = None
        base = X
        while m:
            if m & 1:
                res = base if res is None else self.compose(res, base)
            m >>= 1
            if m:
                base = self.compose(base, base)
        return res

    # ------------------------------------------------------------------------------------------ random access
    def lexpos(self, q, beta):
        for i in range(self.n):
            if q[i] > 0 or (q[i] == 0 and beta[i] < 0):
                return i
        return None

    def ra(self, q, b):
        """random access to the sorting transformation of q - eps*b (q(delta) = -1, b > 0 integral):
        shear-basis rounding + matrix powering + polynomial sorting tail.  Returns (elem, tail_length)."""
        n = self.n
        dl = self.delta
        bd = sum(b[i] * dl[i] for i in range(n))
        if self.check:
            assert sum(q[i] * dl[i] for i in range(n)) == -1
        z = [q[i] + Fr(b[i], bd) for i in range(n)]
        c = self.basis_coeffs(z)
        m = [round(x) for x in c]
        E = self.ident()
        for j in range(n - 1):
            if m[j] > 0:
                E = self.compose(E, self.power_elem(self.Tinv[j], m[j], j, -1))
            elif m[j] < 0:
                E = self.compose(E, self.power_elem(self.T[j], -m[j], j, 1))
        S = E[0]
        q2 = self.rowmul(q, S)
        b2 = self.rowmul(b, S)
        if self.check:
            for i in range(n):
                assert q2[i] == q[i] - sum(m[j] * self.d[j][i] for j in range(n - 1)), 'shear rounding mismatch'
        self.ops.bits('ra_exponent', maxbits_vec(m))
        self.ops.bits('ra_shear_mat', maxbits_mat(E[0], E[1]))
        tail = 0
        while True:
            i = self.lexpos(q2, b2)
            if i is None:
                break
            q2 = self.fire_row(q2, i)
            b2 = self.fire_row(b2, i)
            E = self.letter(E, i)
            tail += 1
            if tail > 10 ** 6:
                raise AssertionError('sorting tail too long')
        self.ops.add('ra')
        self.ops.add('tail', tail)
        self.ops.mx('tail_max', tail)
        self.ops.bits('ra_mat', maxbits_mat(E[0], E[1]))
        self.ops.bits('ra_q', maxbits_vec(q2, c))
        return E, tail

    def sort_direct(self, q, b, cap=10 ** 6):
        """test helper: positive sort of q - eps*b from the identity (no shears)."""
        E = self.ident()
        word = []
        while True:
            i = self.lexpos(q, b)
            if i is None:
                return E, word
            q = self.fire_row(q, i)
            b = self.fire_row(b, i)
            E = self.letter(E, i)
            word.append(i)
            if len(word) > cap:
                raise OverflowError('direct sort cap')

    # ------------------------------------------------------------------------------------------- actual state
    def actual(self, elem, p, hts, H):
        S, R = elem
        C = self.C
        n = self.n
        pC = [p[j] for j in C]
        newC = self.rowmul(pC, S)
        F = self.rowmul(pC, R)
        newp = list(p)
        for a, j in enumerate(C):
            newp[j] = newC[a]
        A = self.A
        for j in self.out:
            newp[j] = p[j] - sum(A[j][C[a]] * F[a] for a in range(n) if F[a])
        newH = H - sum(F[a] * hts[C[a]] for a in range(n) if F[a])
        if self.check:
            AC = self.AC
            for b in range(n):
                assert newC[b] == pC[b] - sum(F[a] * AC[a][b] for a in range(n)), 'positions != p0 - A F'
        return newp, newH, F

    @staticmethod
    def tpos(p, hts, H):
        if all(x <= 0 for x in p):
            return 'dom'
        for s in range(len(p)):
            if p[s] > 0 and p[s] * hts[s] >= H:
                return 'T'
        return None

    def flag(self, p, hts, H):
        if H <= 0:
            return 'H<=0'
        return self.tpos(p, hts, H)

    # --------------------------------------------------------------------------------------------- the macro
    def choose_b(self, pC, ell):
        n = self.n
        dl = self.delta
        cands = [[1] * n] + [[2 if i == k else 1 for i in range(n)] for k in range(n)]
        for b in cands:
            bd = sum(b[i] * dl[i] for i in range(n))
            v = [pC[i] - Fr(ell * b[i], bd) for i in range(n)]
            if any(v):
                return b, bd, v
        raise AssertionError('no b with v != 0')

    def count_letters(self, t, b, bd, v, lmin):
        """number of positive roots z with v(z) > 0 and event time < t (= prefix length at t, left limit)."""
        tot = 0
        for (z0, vz, bz, lm) in lmin:
            # l < (t bd v(z0) - b(z0)) / bd
            y = (t * bd * vz - bz) / bd
            cy = -((-y.numerator) // y.denominator)
            if cy > lm:
                tot += cy - lm
        return tot

    def macro(self, p, hts, H, record=True):
        """returns dict: p, H, F (C-local fired totals), end in {'init-T','init-dom','init-noCpos','exhaust','T','dom'},
        letters (play length), plus diagnostics."""
        n = self.n
        C = self.C
        dl = self.delta
        hts = list(hts)
        res = dict(n=n, r=self.r, M=self.M, k=self.k, shear_wordlen=self.shear_wordlen)
        f0 = self.flag(p, hts, H)
        if f0 == 'H<=0':
            raise ValueError('nonpositive height')
        if f0:
            res.update(p=list(p), H=H, F=[0] * n, end='init-' + f0, letters=0)
            return res
        if not any(p[j] > 0 for j in C):
            res.update(p=list(p), H=H, F=[0] * n, end='init-noCpos', letters=0)
            return res
        pC = [p[j] for j in C]
        ell = sum(pC[i] * dl[i] for i in range(n))
        b, bd, v = self.choose_b(pC, ell)
        res.update(ell=ell, b=b, bd=bd, v=v)

        def q_of(t):
            return [Fr(-b[i], bd) + t * v[i] for i in range(n)]

        # stored lifts with v(z0) > 0: data for the count and the separation bound
        lmin = []
        Hsep = 1
        for (z0, word, a) in self.lifts:
            vz = sum(v[i] * z0[i] for i in range(n))
            if vz > 0:
                bz = sum(b[i] * z0[i] for i in range(n))
                lm = max(-((z0[i]) // dl[i]) for i in range(n))      # ceil(-z0_i/delta_i)
                lmin.append((z0, vz, bz, lm))
                den = bd * vz
                assert den.denominator == 1
                Hsep = max(Hsep, int(den))
        # upper end of the parameter range
        if ell < 0:
            U = Fr(1, -ell)
        else:
            i0 = next(i for i in range(n) if v[i] != 0)
            sgn = 1 if v[i0] > 0 else -1
            vz = abs(v[i0])
            dz = [sgn * self.d[j][i0] for j in range(n - 1)]
            j0 = next(j for j in range(n - 1) if dz[j] != 0)
            D = abs(dz[j0])
            hmin = min(hts)
            N = -((-H) // hmin) + 1
            if isinstance(N, Fr):
                N = int(N)
            U = Fr((1 + N * D) // vz + 1)
        res['U_bits'] = ibits(U)
        res['U'] = U
        res['Hsep'] = Hsep
        res['lmin'] = lmin
        cache = {}

        def state(t):
            if t in cache:
                return cache[t]
            elem, tail = self.ra(q_of(t), b)
            st = self.actual(elem, p, hts, H)
            fl = self.flag(st[0], hts, st[1])
            out = (fl, elem, st)
            cache[t] = out
            self.ops.bits('state', max(maxbits_vec(st[0], st[2]), ibits(st[1])))
            self.ops.bits('t', ibits(t))
            return out

        flU, elemU, stU = state(U)
        if not flU:
            assert ell < 0, 'unlimited range: upper end not flagged'
            if self.check:
                assert not any(stU[0][j] > 0 for j in C), 'state at U does not exhaust C'
            res.update(p=stU[0], H=stU[1], F=stU[2], end='exhaust', letters=self.count_letters(U, b, bd, v, lmin),
                       bisect=0, tL=U, tR=None, block=[])
            return res
        tL, tR = Fr(0), U
        nb = 0
        H2 = Hsep * Hsep
        while (tR - tL) * H2 >= 1:
            tm = (tL + tR) / 2
            if state(tm)[0]:
                tR = tm
            else:
                tL = tm
            nb += 1
        self.ops.add('bisect', nb)
        flL, elemL, stL = state(tL)
        assert not flL
        # final block: sort q(tR) - eps b starting from the left prefix, applying every move to the actual state
        SL = elemL[0]
        qq = self.rowmul(q_of(tR), SL)
        bb = self.rowmul(b, SL)
        cp, cH, cF = list(stL[0]), stL[1], list(stL[2])
        block = []
        A = self.A
        end = None
        prev = None
        while True:
            i = self.lexpos(qq, bb)
            if i is None:
                raise AssertionError('final block exhausted without a flag')
            j = C[i]
            val = cp[j]
            assert val > 0, 'block move not positive for the actual play'
            nH = cH - val * hts[j]
            assert nH > 0, 'block move not affordable'
            prev = (list(cp), cH)
            Aj = A[j]
            for kk in range(self.r):
                if Aj[kk]:
                    cp[kk] -= val * Aj[kk]
            cH = nH
            cF[i] += val
            qq = self.fire_row(qq, i)
            bb = self.fire_row(bb, i)
            block.append(i)
            fl = self.flag(cp, hts, cH)
            if fl:
                assert fl != 'H<=0'
                end = fl
                break
        self.ops.mx('block_max', len(block))
        nL = self.count_letters(tL, b, bd, v, lmin)
        nR = self.count_letters(tR, b, bd, v, lmin)
        res.update(p=cp, H=cH, F=cF, end=end, letters=nL + len(block), bisect=nb, tL=tL, tR=tR, block=block,
                   block_full=nR - nL, prefix_len=nL, prev=prev)
        if record:
            res['queried'] = list(cache.keys())
        return res
