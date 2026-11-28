"""EIG and COX3 rules (numerical versions with tolerance) for adjrun states."""
import itertools
from fractions import Fraction
from mpmath import mp, mpf, polyroots, matrix as mpm
import sys; sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/fable')
from adjrun import coxeter, charpoly_Q, possig_count

def block_gram(C, U, S):
    n = len(U)
    return [[sum(C[a][p]*U[p][q]*C[b][q] for p in range(n) for q in range(n)) for b in S] for a in S]

def cox_data(US):
    cS = coxeter(US); co = charpoly_Q(cS)
    return cS, co

def rule_cox3(C, U, Ssym, tol=None):
    n = len(C)
    for S in itertools.combinations(range(n), 3):
        M = [[Ssym[a][b] for b in S] for a in S]
        co = charpoly_Q(M); det = -co[-1] if len(co) == 4 else None
        # indefinite nondegenerate: det != 0 and not definite (possig in {1,2})
        if co[-1] == 0: continue
        pc = possig_count(M)
        if pc in (0, 3): continue
        US = block_gram(C, U, S); cS, _ = cox_data(US)
        t = sum(cS[i][i] for i in range(3)) + 1
        if t <= -2: return (S, t)
    return None

def rule_eig(C, U, h, kmax=3, tol=None):
    """psi|_S proportional to a left eigencovector of c_S for a positive real eigenvalue != 1."""
    n = len(C); tol = tol or mpf(10) ** (-mp.dps // 3)
    for k in range(2, kmax + 1):
        for S in itertools.combinations(range(n), k):
            US = block_gram(C, U, S); cS, co = cox_data(US)
            from mpmath import eig as _eig
            roots = _eig(mpm([[mpf(cS[i][j].numerator) / cS[i][j].denominator for j in range(k)] for i in range(k)]))[0]
            roots = [roots[i] for i in range(k)]
            hs = [h[i] for i in S]; hn = max(abs(x) for x in hs)
            for nu in roots:
                if abs(nu.imag) > tol or nu.real <= 0 or abs(nu.real - 1) < tol: continue
                nu = nu.real
                # left eigencovector: l (c - nu I) = 0  <=> (c^T - nu I) l^T = 0 ; compute via nullspace numerically
                A = mpm([[mpf(cS[j][i].numerator) / cS[j][i].denominator - (nu if i == j else 0) for j in range(k)] for i in range(k)])
                # check whether hs is in the left kernel: hs * (c - nu I) ~ 0
                r = [sum(hs[a] * (mpf(cS[a][b].numerator) / cS[a][b].denominator - (nu if a == b else 0)) for a in range(k)) for b in range(k)]
                if max(abs(x) for x in r) < tol * hn * (1 + abs(nu)):
                    return (S, nu)
    return None
