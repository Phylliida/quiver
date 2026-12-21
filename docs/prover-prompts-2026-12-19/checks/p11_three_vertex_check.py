# Check of the prover's three-vertex example (#quiverproofs 2026-12-20): root with unit arrows 01, 02, 03, 13, 14, 23,
# B = mu_2 mu_1 (root), x = 1, y = 2. Claim: a stall witness avoiding x exists (shortest (4,0,3)), and the reduced data
# force a three-vertex object of H (k = (3,3,1) on (0,4,3)). We brute-force the stall and run fixed_witness.
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import tlp_orders as tlp
from p11_perp_check import root
from p11_fixed import fixed_witness
from p11_fixed_compare import height_classes, shortest_stall
from p11_transjective import _data
if __name__ == '__main__':
    initial = root(5, [(0, 1, 1), (0, 2, 1), (0, 3, 1), (1, 3, 1), (1, 4, 1), (2, 3, 1)])
    B = tlp.tup(tlp.mut(tlp.mut(initial, 1), 2))
    print('B =', B)
    data = _data(B); print('regular labels', data[1])
    x, y = 1, 2
    classes = list(height_classes(B, data[3]))
    starts = [a for a, p in classes if p[x] > p[y]]
    print('initial classes with p_x > p_y:', len(starts))
    print('shortest stall avoiding x (depth 6):', shortest_stall(B, starts, x, 6))
    # reduced data: contraction (0 -> 4 once, 0 -> 3 three times), k = (l, u, r) on (0, 4, 3)
    l, u, r = 3, 3, 1
    print('signs r < l < u + r:', r < l < u + r, ' Euler norm:', l*l + u*u + r*r - l*u - 3*l*r)
    rep = fixed_witness(B, x, y); print('fixed_witness:', {k: rep[k] for k in rep if k in ('verdict', 'reason', 'pairing')})
    from p11_support import support_witness
    print('support_witness (support <= 2 test):', support_witness(B, x, y))
