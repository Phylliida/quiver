import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end
import random
from itertools import product
rng = random.Random(7)
def q(x, arrows):
    return sum(v*v for v in x) - sum(x[t]*x[h] for t, h in arrows)
# (p,q)=(1,2) core: a->b, b=>c, d->c ; signs k_a>=1, k_d>=1 (F=-k_a, G=-k_d)
arrows = [(0, 1), (1, 2), (1, 2), (3, 2)]
k = (2, 2, 1, 1)
print('core(1,2) k', k, 'q', q(k, arrows), 'End', dim_end(k, arrows, rng))
for x in product(range(6), repeat=4):
    if x[0] >= 1 and x[3] >= 1 and sum(x) < 6 and q(x, arrows) == 1:
        print('  smaller q=1', x, 'End', dim_end(x, arrows, rng))
# crossing: a->b, b->z, a=>z (m arrows); signs k_b>0 (F=-k_b), k_a>k_b (G=k_b-k_a)
for m in range(2, 8):
    arrows = [(0, 1), (1, 2)] + [(0, 2)]*m
    k = (m+1, 1, 1)
    print('crossing m', m, 'k', k, 'q', q(k, arrows), 'End', dim_end(k, arrows, rng))
    for x in product(range(m+3), repeat=3):
        if x[1] >= 1 and x[0] > x[1] and sum(x) < m+3 and q(x, arrows) == 1:
            print('  smaller q=1', x, 'End', dim_end(x, arrows, rng))
