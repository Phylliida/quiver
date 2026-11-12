"""Cyclically ordered quivers (Fomin–Neville): proper cyclic orderings, unipotent companion, Alexander polynomial."""
import itertools, sys
sys.path.insert(0, 'src')
from qm import *

def proper_orders(q, n):
    """all cyclic orders (tuples starting with vertex 0) for which every vertex is proper:
    every 2-path a->v->b has a<v<b in clockwise cyclic order."""
    M = mat(q, n); res = []
    for rest in itertools.permutations(range(1, n)):
        perm = (0,) + rest
        pos = {v: i for i, v in enumerate(perm)}
        ok = True
        for v in range(n):
            ins = [a for a in range(n) if M[a][v] > 0]
            outs = [b for b in range(n) if M[v][b] > 0]
            for a in ins:
                for b in outs:
                    if not ((pos[v] - pos[a]) % n < (pos[b] - pos[a]) % n):
                        ok = False; break
                if not ok: break
            if not ok: break
        if ok: res.append(perm)
    return res

def unip(q, n, perm):
    M = mat(q, n)
    U = [[0] * n for _ in range(n)]
    for i in range(n):
        U[i][i] = 1
        for j in range(i + 1, n):
            U[i][j] = -M[perm[i]][perm[j]]
    return U

def det(A):
    n = len(A)
    if n == 1: return A[0][0]
    if n == 2: return A[0][0] * A[1][1] - A[0][1] * A[1][0]
    s = 0
    for j in range(n):
        if A[0][j] == 0: continue
        minor = [row[:j] + row[j + 1:] for row in A[1:]]
        s += (-1) ** j * A[0][j] * det(minor)
    return s

def alex(U):
    """values of det(t U - U^T) at t=2..2+n (determines the Alexander polynomial)."""
    n = len(U)
    return tuple(det([[t * U[i][j] - U[j][i] for j in range(n)] for i in range(n)]) for t in range(2, 3 + n))
