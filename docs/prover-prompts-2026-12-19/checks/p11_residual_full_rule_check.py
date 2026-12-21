# Coordinator check (2026-12-21) of the prover's full residual rule on the two paths (reflected picture):
#   YES iff (T has a backward edge and (q >= 2 or some neutral component meets u))
#        or (W has a backward edge and (p >= 2 or some neutral component meets v)).
# T: t - i one edge (backward = i -> t), u -> t, i =p=> v.  W: w - j one edge (backward = w -> j), w -> v, u =q=> j.
# Neutral configurations: none, arm at u (u -> z), arm at v (z -> v), connector (u -> n -> v).
# Bounded brute force (entries <= 4): exceptional with F' = k_u - k_t < 0 and G' = k_v - k_w < 0.
# Also checks the prover's explicit arm construction y = p+1, z = d, x = y + d^2, w = x, i = p y, t = x + p y - 1.
import sys
import random
from itertools import product
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end


def qf(x, arrows):
    return sum(c * c for c in x) - sum(x[s] * x[h] for s, h in arrows)


def build(t_back, w_back, p, q, neutral, d=1):
    u, t, i, w, j, v = 0, 1, 2, 3, 4, 5
    A = [(u, t)] + [(i, v)] * p + [(w, v)] + [(u, j)] * q
    A.append((i, t) if t_back else (t, i))
    A.append((w, j) if w_back else (j, w))
    n = 6
    if neutral == 'arm_u':
        A += [(u, 6)] * d
        n = 7
    elif neutral == 'arm_v':
        A += [(6, v)] * d
        n = 7
    elif neutral == 'conn':
        A += [(u, 6), (6, v)]
        n = 7
    return A, n


def main(seed=79):
    rng = random.Random(seed)
    # explicit arm construction (T backward, W outward, q = 1, arm u =d=> z), W contracted to the edge j -> w
    for p in (1, 2):
        for d in (1, 2):
            A, n = build(True, False, p, 1, 'arm_u', d)
            y = p + 1
            x = y + d * d
            k = [x, x + p * y - 1, p * y, x, x, y, d]      # u, t, i, w, j, v, z  (j carries x via the identity)
            ok = qf(k, A) == 1 and dim_end(k, A, rng) == 1 and k[0] < k[1] and k[5] < k[3]
            print('arm construction p=%d d=%d k=%s: norm %d, %s' % (p, d, k, qf(k, A), 'exceptional, both signs' if ok else 'FAILS'), flush=True)
    agree = mism = 0
    for t_back in (False, True):
        for w_back in (False, True):
            for p in (1, 2):
                for q in (1, 2):
                    for neutral in ('none', 'arm_u', 'arm_v', 'conn'):
                        A, n = build(t_back, w_back, p, q, neutral)
                        found = None
                        for k in product(range(5), repeat=n):
                            if k[0] < k[1] and k[5] < k[3] and qf(k, A) == 1 and dim_end(k, A, rng) == 1:
                                found = k
                                break
                        meets_u = neutral in ('arm_u', 'conn')
                        meets_v = neutral in ('arm_v', 'conn')
                        rule = (t_back and (q >= 2 or meets_u)) or (w_back and (p >= 2 or meets_v))
                        ok = (found is not None) == rule
                        agree += ok
                        mism += not ok
                        print('T_back=%d W_back=%d p=%d q=%d %-5s: rule %s, brute %s%s' % (
                            t_back, w_back, p, q, neutral, 'YES' if rule else 'NO',
                            str(found) if found else 'none', '' if ok else '   <-- MISMATCH'), flush=True)
    print('agree %d, mismatch %d (NO = no solution with entries <= 4)' % (agree, mism))


if __name__ == '__main__':
    main()
