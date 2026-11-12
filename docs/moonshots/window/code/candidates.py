"""Candidate acyclic quivers for a quiver B (writeup Lemma candidate), enumerated by branch and bound on Neville's
exact formula for the Markov invariant [Ne, Prop. markov positive]:
    M_Q = n - a_1 = sum_{i<j} b_ij * P_ij,   P = (I - N)^{-1}  (P_ij = weighted number of directed paths i -> j),
valid for acyclic Q topologically labelled (b_ij >= 0 for i < j).  Every term is >= b_ij^2 and nondecreasing in all
weights, and P_ij is final once column j is filled bottom-up, so partial sums are lower bounds.

candidates(f) -> list of canonical upper tuples of connected acyclic quivers with Coxeter polynomial f
(f = charpoly of c_U, lowest degree first, as in mutation_acyclic.fl_adjugate).
"""
import sys, time, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M

def det_int(A):
    """Bareiss fraction-free determinant of an integer matrix."""
    A = [r[:] for r in A]; n = len(A); sgn = 1; prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            for i in range(k + 1, n):
                if A[i][k]:
                    A[k], A[i] = A[i], A[k]; sgn = -sgn; break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sgn * A[n - 1][n - 1]

def fval(f, x):
    v = 0
    for c in reversed(f): v = v * x + c
    return v

def coxpoly(Bq):
    U = M.companion(Bq, list(range(len(Bq)))); f, _ = M.fl_adjugate(M.coxeter(U)); return f

def enumerate_acyclic(n, Mval, test=None, stats=None):
    """all topologically labelled acyclic weight matrices (upper tuples) with Markov invariant exactly Mval,
    passing test(b) (b = n x n upper-triangular weight list of lists). Columns j = 1..n-1, rows i = j-1..0."""
    pairs = [(i, j) for j in range(1, n) for i in range(j - 1, -1, -1)]
    b = [[0] * n for _ in range(n)]; P = [[int(i == j) for j in range(n)] for i in range(n)]
    out = []; st = stats if stats is not None else {}
    st.setdefault('nodes', 0); st.setdefault('leaves', 0)
    def rec(idx, msum):
        st['nodes'] += 1
        if idx == len(pairs):
            if msum == Mval:
                st['leaves'] += 1
                if test is None or test(b): out.append(tuple(b[i][j] for i in range(n) for j in range(i + 1, n)))
            return
        i, j = pairs[idx]
        base = sum(P[i][k] * b[k][j] for k in range(i + 1, j))   # paths i -> k -> ... -> j through assigned b_kj
        w = 0
        while True:
            Pij = w + base; add = w * Pij
            if msum + add > Mval: break
            b[i][j] = w; P[i][j] = Pij
            # remaining entries of later columns only add; but also a lower bound from column structure is 0
            rec(idx + 1, msum + add)
            w += 1
        b[i][j] = 0; P[i][j] = 0 if i != j else 1
    rec(0, 0)
    return out

def candidates(f, connected=True, stats=None):
    n = len(f) - 1; Mval = n + f[n - 1]   # f = x^n + a1 x^(n-1) + ... ; M = n - a1 ; a1 = f[n-1]
    Mval = n - f[n - 1]
    # quick tests: f(x) = det(x U + U^T) at a few integers
    pts = [1, -1, 2, -2, 3]
    vals = [fval(f, x) for x in pts]
    def test(b):
        Bq = [[(b[i][j] if i < j else -b[j][i]) if i != j else 0 for j in range(n)] for i in range(n)]
        if connected and not M.is_connected(Bq): return False
        U = M.companion(Bq, list(range(n)))
        for x, v in zip(pts, vals):
            A = [[x * U[i][j] + U[j][i] for j in range(n)] for i in range(n)]
            if det_int(A) != v: return False
        return coxpoly(Bq) == list(f)
    raw = enumerate_acyclic(n, Mval, test, stats)
    canon = sorted(set(M.canonical(M.from_upper(t)) for t in raw))
    return canon

def reflection_classes(canon):
    cl = {}
    for t in canon:
        r = M.reflection_class(M.from_upper(t)); cl.setdefault(r, []).append(t)
    return cl

if __name__ == '__main__':
    u = tuple(int(x) for x in sys.argv[1].split(','))
    B = M.from_upper(u); n = len(B)
    U = M.companion(B, list(range(n)))
    sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/tools')
    argv = list(sys.argv); import tp_classes; sys.argv = argv
    cl = tp_classes.classes(B)
    if not cl: print('Lambda(B) empty'); sys.exit()
    f, _ = M.fl_adjugate(M.coxeter(M.companion(B, cl[0])))
    st = {}; t0 = time.time(); c = candidates(f, stats=st)
    print('f', f, 'M', n - f[n - 1], 'candidates', len(c), st, 'time %.2f' % (time.time() - t0))
    rc = reflection_classes(c)
    print('reflection classes', len(rc))
    for r, mem in list(rc.items())[:10]: print(' ', r, len(mem))
