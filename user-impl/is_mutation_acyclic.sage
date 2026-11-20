import itertools
# Human implementation of Claude's algorithm

def reflect(x,y,A):
    #takes 2 vectors and the A = U + U.T matrix, computes the reflection of x over y.
    return x - y*(x * A * y)

def beacon_vector(Companion, s):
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
    return beacon_vector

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

def is_mutation_acyclic(U, s=1.12, print_reflections=False, return_Cs=False):
    # determines if the (unique most proper) unipotent companion is of a mutation acyclic quiver
    n = U.dimensions()[0]
    A = U + U.T
    C_vectors = identity_matrix(n)
    beacon = beacon_vector(-U**-1 * U.T, s)
    for i in range(n):
        C_vectors[i] = normalize(C_vectors[i], beacon)
    while True:
        result = descend(C_vectors, beacon, A)
        if print_reflections:
            print(result)
        if not result:
            break
    B = U.T - U
    R = ClusterQuiver(matrix([[C_vectors[i] * B * C_vectors[j] for i in range(n)] for j in range(n)]))
    if return_Cs:
        return R.is_acyclic(), R, C_vectors
    else:
        return R.is_acyclic()
