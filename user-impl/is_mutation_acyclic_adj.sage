import itertools
# Human implementation of Claude's algorithm

def reflect(x,y,A):
    #takes 2 vectors and the A = U + U.T matrix, computes the reflection of x over y.
    return x - y*(x * A * y)

def beacon_vector(Companion, s, U):
    # Takes the companion matrix -U U^-T and a positive rational number s, gives the vector we descend toward.
    # Pick an arbitrary s (there are at most finitely many bad values, a question for later)
    Vs = Companion.eigenvectors_left()
    Vs = sorted(Vs, key=lambda x: abs(x[0]))
    lam_plus = Vs[-1][0]
    v_plus = Vs[-1][1][0]
    lam_minus = Vs[0][0]
    v_minus = Vs[0][1][0]

    # Claims: There's a unique largest (and hence smallest) norm choice, it'll be real.
    assert abs(Vs[-2][0]) < abs(Vs[-1][0]), "Eigen tie"
    assert abs(abs(lam_plus) - abs(1/lam_minus)) < 0.0001, "unexpected eigenvalues"
    assert all([RR(x) == x for x in v_plus]), "unexpected entry"

    w = v_plus + v_minus #had to ask claude about these 4 lines. We have a sign choice in the E.vectors.
    x = (U.T).inverse() * w   # λ₊+λ₋ = χ_U(x,-)
    if w * x < 0:             # w·U⁻ᵀw = χ_U(x,x)
        v_minus = -v_minus
    assert w*x != 0, f"(if w*x == 0 the order is degenerate: skip it)"

    beacon_vector = s*v_plus + (1/s)*v_minus
    return beacon_vector, certify_window(lam_plus, v_plus, v_minus, s)

def certify_window(lam_plus, v_plus, v_minus, s):
    # least M with s^2*lam_plus^(2M) above and s^2*lam_plus^(-2M) below all |v_minus[k]/v_plus[k]|:
    # beyond +-M the sign patterns of the rows of C_m no longer change (Lemma gset)
    if any(x == 0 for x in v_plus) or any(x == 0 for x in v_minus): return 40
    r = [abs(v_minus[k]/v_plus[k]) for k in range(len(v_plus))]
    M = 0
    while not (s^2*lam_plus^(2*M) > max(r) and s^2*lam_plus^(-2*M) < min(r)):
        M += 1
    return M

def normalize(c, beacon_vector):
    # if pairing is negative, replace c with -c.
    #use as c = normalize(c,...)
    if c*beacon_vector < 0:
        c = -c
    return c

def possig3(M):
    # number of positive eigenvalues of a symmetric 3x3 integer matrix
    # (Descartes' rule on the charpoly; exact, because the roots are real)
    co = [c for c in M.charpoly().list()[::-1] if c != 0]
    return sum(1 for a, b in zip(co, co[1:]) if a*b < 0)

def shadow_fires(C, beacon, A, U):
    # stopping rules: NO-certificates that cannot occur in a run ending obtuse
    # (docs/adjacent-descent/PATCH-PROPOSAL.md; soundness via TERMINATION-PROOF Lemma 6.1)
    n = C.nrows(); G = C*A*C.T; h = [C[i]*beacon for i in range(n)]
    if any(h[i]^2 + h[j]^2 - G[i,j]*h[i]*h[j] <= 0 for i in range(n) for j in range(i+1, n)):
        return True                                              # pair rule
    if any(possig3(G.matrix_from_rows_and_columns(T, T)) <= 1
           for T in Combinations(range(n), 3)):                  # triple-signature rule
        return True
    Z = []                                                       # imaginary-cone consistency (ICC)
    for i in range(n):
        for j in range(i+1, n):
            if G[i,j] <= -2: Z.append(C[i] + C[j])
            elif G[i,j] == 2:
                d = C[i] - C[j]; Z.append(d if d*beacon > 0 else -d)
    ZA = [z*A for z in Z]
    if any(ZA[a]*Z[b] > 0 for a in range(len(Z)) for b in range(a+1, len(Z))):
        return True
    # Euler-inverse rules for a subset S in state order, E_S its upper unitriangular chi-Gram, P = E_S^{-1}
    # (docs/adjacent-descent/PROVER-INSIGHTS.md R4.1, R5.1, R6.1). In an obtuse shadow 0 < J(S) = h_S P h_S^T,
    # and J(S) is bounded above by the heights through the Coxeter trace b = k - tr(P E_S^T) = k + tr(c_S) >= 0:
    # J <= sum h_i^2 + w sum_{i<j} h_i h_j with w = m(1+m)^(k-2), m = isqrt(b) (path shadow), and
    # (k-1)^(k-1) J^2 <= (k+b)^(k-1) (sum h_i^2)^2 (quotient). Tested on height-sorted prefixes and triples.
    E = C*U*C.T
    order = sorted(range(n), key=lambda i: (h[i], i))
    for S in [sorted(order[:k]) for k in range(2, n+1)] + [list(T) for T in Combinations(range(n), 3)]:
        k = len(S); hS = vector([h[i] for i in S])
        ES = E.matrix_from_rows_and_columns(S, S); P = ES.inverse()
        J = hS * P * hS
        if J <= 0:
            return True
        b = ZZ(k - (P * ES.T).trace())
        if b < 0:
            return True
        m = isqrt(b); w = m*(1+m)^(k-2); H = hS * hS
        if sum((w - P[i,j])*hS[i]*hS[j] for i in range(k) for j in range(i+1, k)) < 0:
            return True                                          # path shadow
        if (k-1)^(k-1) * J^2 > (k+b)^(k-1) * H^2:
            return True                                          # quotient
    return False

def flip_fires(C, m, p, al, v, A):
    # flip rule (PROVER-INSIGHTS R6.2), at the selected move m -> v: if v = al*p - m with al >= 2, then
    # u = 2m - al*p, and p + k for a state vector k with A(p,k) <= -2, lie in imaginary cones of pair shadows,
    # so in an obtuse shadow A(u, p + k) <= 0
    if al < 2 or v != al*p - m: return False
    u = 2*m - al*p
    return any(p*A*k <= -2 and u*A*(p + k) > 0 for k in C.rows() if k != m and k != p)


def descend(C_vectors, beacon_vector, A):
    # Takes the given C vectors and beacon, and finds a reflection that moves the distances closer to the beacon.
    # returns a new C-vector collection, or False if there is no descent.
    # Note: update to C_vectors happens in place, returns pair that we could reflect or False if none found
    n = A.dimensions()[0]
    for i,j in itertools.product(range(n),repeat=2):
        if i == j: continue
        r = reflect(C_vectors[i], C_vectors[j], A)
        if abs(r*beacon_vector) < C_vectors[i]*beacon_vector:
            r = normalize(r, beacon_vector)
            C_vectors[i] = r
            return (i,j)
    return False

def descend_adjacent(C, beacon, U):
    # one height-lowering Hurwitz move on a wiggle-adjacent pair; the rows of C keep an upper
    # unitriangular Gram matrix C*U*C.T. Returns ((a,b), new C) or False.
    n = C.nrows(); G = C * U * C.T
    prec = [[False]*n for _ in range(n)]     # prec[a][b]: a precedes b (transitive closure of G[a,b] != 0)
    for a in reversed(range(n)):
        for b in range(a+1, n):
            prec[a][b] = G[a,b] != 0 or any(prec[a][r] and prec[r][b] for r in range(a+1, b))
    for a, b in itertools.combinations(range(n), 2):
        al = G[a,b]
        if al <= 0 or any(prec[a][r] and prec[r][b] for r in range(a+1, b)): continue   # not wiggle-adjacent
        L = [r for r in range(a+1, b) if prec[r][b]]; R = [r for r in range(a+1, b) if not prec[r][b]]
        rows = [C[i] for i in list(range(a)) + L + [a, b] + R + list(range(b+1, n))]
        p = a + len(L)                        # wiggles put a, b at positions p, p+1
        for moved, pivot in ((b, a), (a, b)):
            r = C[moved] - al*C[pivot]
            if abs(r*beacon) < C[moved]*beacon:
                v = normalize(r, beacon)
                rows[p], rows[p+1] = (v, C[a]) if moved == b else (C[b], v)
                return (a, b), matrix(rows), (C[moved], C[pivot], al, v)
    return False


def st_ok(U, eps):
    n = U.nrows()
    for a in range(n):
        for b in range(a+1, n):
            if eps[a] == eps[b] and U[a,b] > 0: return False
            if eps[a] == -1 and eps[b] == 1 and U[a,b] != 0: return False
    return True

def certify(U, Gam, mmax=40):
    # row k of Cm = coordinates of c^m e_k in the basis given by the rows of Gam
    c = -U**-1 * U.T
    Ginv = Gam.inverse()
    for m in [0] + [k*t for k in range(1, mmax+1) for t in (1, -1)]:
        Cm = (c**m).T * Ginv
        eps = []
        for row in Cm.rows():
            if row == 0: break
            if all(x >= 0 for x in row): eps.append(1)
            elif all(x <= 0 for x in row): eps.append(-1)
            else: break
        else:
            if st_ok(U, eps) or st_ok(U, [-e for e in eps]): return m
    return None

def is_mutation_acyclic(U, s=None, print_reflections=False, return_Cs=False):
    # determines if the (unique most proper) unipotent companion is of a mutation acyclic quiver
    n = U.dimensions()[0]
    A = U + U.T
    C_vectors = identity_matrix(n)
    if s is None: s = AA(2)^(1/(2*(n+1)))     # s^2 of degree n+1: no height ever vanishes at a seed order
    beacon, mmax = beacon_vector(-U**-1 * U.T, s, U)
    for i in range(n):
        C_vectors[i] = normalize(C_vectors[i], beacon)
    # a dominant eigenvalue rho < 0 is never braid equivalent to an acyclic Euler form (TERMINATION Prop. 1.2:
    # that case forces rho > 1), so no run can end obtuse
    rho = max((-U**-1 * U.T).charpoly().roots(AA, multiplicities=False), key=abs)
    if rho < 0:
        return (False, None, C_vectors) if return_Cs else False
    # Pair, the Euler-inverse rules on prefixes and the flip rule already stop every infinite run
    # (PROVER-INSIGHTS R5-R6). The entry cap E = (n(1+max|U|))^ceil(n^6/2+3n^5/2+15n^4/2+15n^3/4) (CAP.md) is
    # kept as a sound backstop. We stop only when an entry has more bits than the bound 2^Ebits > E, which is
    # still sound and avoids building the huge integer E.
    Ebits = ceil(n^6/2+3*n^5/2+15*n^4/2+15*n^3/4) * Integer(n*(1+max(abs(x) for x in U.list()))).nbits()
    while True:
        if shadow_fires(C_vectors, beacon, A, U) or max(abs(x) for x in C_vectors.list()).nbits() > Ebits:
            return (False, None, C_vectors) if return_Cs else False
        result = descend_adjacent(C_vectors, beacon, U)
        if print_reflections:
            print(result[:2] if result else result)
        if not result:
            break
        if flip_fires(C_vectors, *result[2], A):
            return (False, None, C_vectors) if return_Cs else False
        C_vectors = result[1]
    B = U.T - U
    R = ClusterQuiver(matrix([[C_vectors[i] * B * C_vectors[j] for i in range(n)] for j in range(n)]))
    G = C_vectors * U * C_vectors.T     # upper unitriangular throughout the adjacent descent
    ok = all(G[a,b] <= 0 for a in range(n) for b in range(a+1, n)) and certify(U, C_vectors, mmax) is not None
    if return_Cs:
        return ok, R, C_vectors
    else:
        return ok
