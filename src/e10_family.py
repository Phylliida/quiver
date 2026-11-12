"""Check pass of the extremal family A_R <-> B_R and size of sublevel component. args: Rlo Rhi"""
import sys
sys.path.insert(0, 'src')
from qm import *
from pot import *
n = 4
for R in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    A = (-R, -R, R-1, -2, R-2, -R); B = (-R, -(R-2), 2, -(R-1), R, -R)
    L = 2*R*R - 3*R - 3
    best = minimax_pot(canon(A, n), n, mpot, L, unlabeled=True, limit=3000000)
    cb = canon(B, n)
    below = [q for q, v in best.items() if v < L]
    nf = [q for q in below if not fork_points(q, n)]
    print('R', R, 'L', L, 'pass(A,B)', best.get(cb), 'nodes<=L', len(best), 'nodes<L', len(below), 'nonforks<L', len(nf),
          'B below L?', cb in below, flush=True)
