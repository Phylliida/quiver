# Coordinator check (2026-12-20): two-sided mixed minimum (m,1,1,n) on a<-b->c<-d, generic End over GF(1000003).
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end
import random
from itertools import product
rng = random.Random(11)
def q(x, arrows):
    return sum(v*v for v in x) - sum(x[t]*x[h] for t, h in arrows)
# a<-b->c<-d : vertices a=0,b=1,c=2,d=3; m arrows b->a, one b->c, n arrows d->c. F=-x_a, G=-x_d.
for m in range(2, 5):
    for n in range(2, 5):
        arrows = [(1, 0)]*m + [(1, 2)] + [(3, 2)]*n
        k = (m, 1, 1, n)
        line = f'm={m} n={n} q(k)={q(k, arrows)} End(k)={dim_end(k, arrows, rng)}'
        smaller = [x for x in product(range(m+n+2), repeat=4)
                   if x[0] >= 1 and x[3] >= 1 and sum(x) < sum(k) and q(x, arrows) == 1]
        schur = [x for x in smaller if dim_end(x, arrows, rng) == 1]
        print(line, 'smaller q=1:', len(smaller), 'of which exceptional:', schur)
