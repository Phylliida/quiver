# Search X in GL(9,Z) with X C1 = C2 X for the Fig 3 pairs (cosquares with parent-array labelling, identity order).
import json, sys, itertools, random
import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy import ZZ
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/formalization-survey/coq4/scripts')
F = json.load(open('/tmp/coq4/figs.json'))

def cosq(name):
    d = F[name]; n = d['n']
    B = [[0]*n for _ in range(n)]
    for a, b in d['arrows']: B[a][b] += 1; B[b][a] -= 1
    U = sp.Matrix(n, n, lambda i, j: 1 if i == j else (-B[i][j] if i < j else 0))
    return (U.inv().T * U).applyfunc(int), U

def intkernel(C1, C2):
    n = C1.shape[0]
    # unknown X flattened row-major: X[i,j] -> i*n+j. Equation (X C1 - C2 X)[i,k] = sum_j X[i,j] C1[j,k] - sum_j C2[i,j] X[j,k]
    A = [[0]*(n*n) for _ in range(n*n)]
    for i in range(n):
        for k in range(n):
            r = i*n+k
            for j in range(n):
                A[r][i*n+j] += int(C1[j, k])
                A[r][j*n+k] -= int(C2[i, j])
    N = 10**6
    rows = [[(1 if c == r else 0) for c in range(n*n)] + [N*A[q][r] for q in range(n*n)] for r in range(n*n)]
    M = DomainMatrix([[ZZ(x) for x in row] for row in rows], (n*n, 2*n*n), ZZ).lll()
    Ml = M.to_Matrix().tolist()
    ker = [row[:n*n] for row in Ml if all(x == 0 for x in row[n*n:])]
    return ker

def search(C1, C2, ker, n=9, tries=2000000, seed=1):
    K = np.array(ker, dtype=float)
    d = len(ker)
    rng = random.Random(seed)
    # first: single basis vectors and pairs
    for rad in [1, 2]:
        for _ in range(tries // 2):
            a = [rng.randint(-rad, rad) for _ in range(d)]
            X = (np.array(a) @ K).reshape(n, n)
            dt = np.linalg.det(X)
            if abs(abs(dt) - 1) < 1e-6:
                Xi = sp.Matrix(n, n, [int(round(x)) for x in X.flatten()])
                if abs(Xi.det()) == 1 and Xi * C1 == C2 * Xi:
                    return Xi
    return None

if __name__ == '__main__':
    out = {}
    for L, R in [('F3aL', 'F3aR'), ('F3bL', 'F3bR'), ('F3cL', 'F3cR')]:
        C1, _ = cosq(L); C2, _ = cosq(R)
        ker = intkernel(C1, C2)
        print(L, R, 'kernel dim', len(ker), flush=True)
        X = search(C1, C2, ker)
        print(' found', X is not None, flush=True)
        if X is not None:
            Xinv = X.inv()
            print(' max|X|', max(abs(x) for x in X), 'max|Xinv|', max(abs(x) for x in Xinv))
            I = lambda M: [[int(x) for x in r] for r in M.tolist()]
            out[L+R] = {'C1': I(C1), 'C2': I(C2), 'X': I(X), 'Xinv': I(Xinv)}
    json.dump(out, open('/tmp/coq4/conj.json', 'w'))
