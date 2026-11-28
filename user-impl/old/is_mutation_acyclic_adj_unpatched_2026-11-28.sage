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
                return (a, b), matrix(rows)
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
    while True:
        result = descend_adjacent(C_vectors, beacon, U)
        if print_reflections:
            print(result)
        if not result:
            break
        C_vectors = result[1]
    B = U.T - U
    R = ClusterQuiver(matrix([[C_vectors[i] * B * C_vectors[j] for i in range(n)] for j in range(n)]))
    G = C_vectors * U * C_vectors.T     # upper unitriangular throughout the adjacent descent
    ok = all(G[a,b] <= 0 for a in range(n) for b in range(a+1, n)) and certify(U, C_vectors, mmax) is not None
    if return_Cs:
        return ok, R, C_vectors
    else:
        return ok
