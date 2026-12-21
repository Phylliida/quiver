# Coordinator check (2026-12-21) of the prover's NO claim: T inward, W outward, q = 1, no neutral neighbours at u.
# Reflected picture: u -> t, T a path t = a_0 - ... - a_L with at least one edge pointing toward t, only a_L =p=> v;
# W a path w = b_0 - ... - b_M with every edge pointing toward w (outward for W), u -> b_M (q = 1), w -> v;
# optionally a neutral arm z -> v at v (allowed by the claim). Rows F' = k_u - k_t, G' = k_v - k_w.
# Bounded brute force: any exceptional with F' < 0 and G' < 0 and entries <= B refutes the claim.
import sys
import random
from itertools import product
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end


def qf(x, arrows):
    return sum(c * c for c in x) - sum(x[s] * x[h] for s, h in arrows)


def main(seed=73):
    rng = random.Random(seed)
    tested = 0
    for L in (1, 2):
        for orient in product((0, 1), repeat=L):        # 1 = edge points toward t
            if not any(orient):
                continue
            for M in (0, 1):
                for p in (1, 2, 3):
                    for arm in (False, True):
                        # vertices: u, a_0..a_L, b_0..b_M, v, [z]
                        u = 0
                        a = list(range(1, L + 2))
                        b = list(range(L + 2, L + 3 + M))
                        v = L + 3 + M
                        n = v + 1 + (1 if arm else 0)
                        A = [(u, a[0])] + [(a[-1], v)] * p + [(b[0], v), (u, b[-1])]
                        for jj, o in enumerate(orient):
                            A.append((a[jj + 1], a[jj]) if o else (a[jj], a[jj + 1]))
                        for jj in range(M):
                            A.append((b[jj + 1], b[jj]))                 # toward w = b_0
                        if arm:
                            A.append((n - 1, v))
                        B = 5 if n <= 5 else (4 if n <= 6 else 3)
                        bad = None
                        for k in product(range(B + 1), repeat=n):
                            if k[u] < k[a[0]] and k[v] < k[b[0]] and qf(k, A) == 1 and dim_end(k, A, rng) == 1:
                                bad = k
                                break
                        tested += 1
                        print('L=%d orient=%s M=%d p=%d arm=%d (entries<=%d): %s' % (
                            L, orient, M, p, arm, B, 'REFUTATION ' + str(bad) if bad else 'none'), flush=True)
                        assert bad is None
    print('%d instances, no solution within the bounds; OK' % tested)


if __name__ == '__main__':
    main()
