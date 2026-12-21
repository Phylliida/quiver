# Coordinator check (2026-12-21) of the prover's rule for the residual two-path case (reflected picture).
# T: path t - i (one edge, either orientation), u -> t, i =p=> v.  W: path w - j (one edge, either orientation),
# w -> v, u =q=> j.  Optional neutral connector n with u -> n -> v.  Rows F' = k_u - k_t, G' = k_v - k_w.
# Prover's rule: YES iff (T inward and q >= 2) or (W inward and p >= 2) or (T inward and W inward and connector),
# where "T inward" = the edge points toward t (i -> t), and dually "W inward" = the edge points away from w (w -> j).
# Revised rule (consistent with the prover's later reduction): YES iff (T inward and (q >= 2 or connector)) or
# (W inward and (p >= 2 or connector)).
# Brute force: exceptional with F' < 0, G' < 0, entries <= B = 4.  A YES predicted by the rule but not found, or a found
# solution where the rule says NO, is printed; NO answers are only "none within the bound".
import sys
import random
from itertools import product
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end


def qf(x, arrows):
    return sum(c * c for c in x) - sum(x[s] * x[h] for s, h in arrows)


def main(seed=67):
    rng = random.Random(seed)
    agree = disagree = 0
    agree2 = [0]
    for t_in in (False, True):
        for w_in in (False, True):
            for p in (1, 2):
                for q in (1, 2):
                    for conn in (False, True):
                        u, t, i, w, j, v = 0, 1, 2, 3, 4, 5
                        A = [(u, t)] + [(i, v)] * p + [(w, v)] + [(u, j)] * q
                        A.append((i, t) if t_in else (t, i))
                        A.append((w, j) if w_in else (j, w))
                        n = 6
                        if conn:
                            A += [(u, 6), (6, v)]
                            n = 7
                        B = 4
                        found = None
                        for k in product(range(B + 1), repeat=n):
                            if k[u] < k[t] and k[v] < k[w] and qf(k, A) == 1 and dim_end(k, A, rng) == 1:
                                found = k
                                break
                        rule = (t_in and q >= 2) or (w_in and p >= 2) or (t_in and w_in and conn)
                        rule2 = (t_in and (q >= 2 or conn)) or (w_in and (p >= 2 or conn))
                        ok = (found is not None) == rule
                        ok2 = (found is not None) == rule2
                        agree2[0] += ok2
                        agree += ok
                        disagree += not ok
                        print('T_in=%d W_in=%d p=%d q=%d conn=%d (entries<=%d): rule %s, brute %s%s' % (
                            t_in, w_in, p, q, conn, B, 'YES' if rule else 'NO',
                            str(found) if found else 'none', '' if ok else '   <-- MISMATCH'), flush=True)
                        if not ok2:
                            print('   revised rule disagrees here too', flush=True)
    print('first rule (both inward + connector): agree %d, mismatch %d' % (agree, disagree))
    print('revised rule (one inward side + (other bundle >= 2 or connector)): agree %d of %d' % (agree2[0], agree + disagree))


if __name__ == '__main__':
    main()
