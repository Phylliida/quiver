"""Trace a first-found run: per step the move, block Gram pattern (signs), heights (log10), and the
radical coordinates r(gamma) = (chi(d1,gamma), chi(d2,gamma)) of block vectors."""
import sys, ast, math
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
import core, sympy
from iso_block import radical
U = ast.literal_eval(sys.argv[1]); k = int(sys.argv[2]); nsteps = int(sys.argv[3]); D = int(sys.argv[4]) if len(sys.argv) > 4 else 120
n = len(U); G = [row[:k] for row in U[:k]]; R = radical(G)
psi, _ = core.psi_fixed(U, 'alg', D)
Um = sympy.Matrix(U)
def chi(x, y): return sum(x[i] * U[i][j] * y[j] for i in range(n) for j in range(n) if x[i] and y[j])
dfull = [r + [0] * (n - k) for r in R]
C = [[int(i == j) for j in range(n)] for i in range(n)]
for t in range(nsteps):
    info = core.run(U, psi, D, cap=t, tail=1, kblock=k)
    if t == 0: prevC = info['C']
    Cc = info['C']; h = info['h']; S = info['S']
    mv = info['moves'][-1] if info['moves'] else None
    rr = [(chi(dfull[0], v), chi(dfull[1], v)) for v in Cc]
    ids = info['ident']
    lab = ''.join('B' if i < k else 'o' for i in ids)
    print(t, mv, lab, ['%.2f' % (math.log10(x) - D) if x > 0 else '-inf' for x in h], 'r', rr[:k + 2])
