# Coordinator check (2026-12-21): deep-branch comparison for the decision under (C).
# Consumes deep_cases() from the prover's checks/p11_condition_c_check.py, yielding (branch, E, F, G, expected).
# For each case: (1) decide(E, F, G, trace) must visit `branch` and return `expected`; (2) independently of
# `expected`, an exhaustive search (entries <= B, B chosen by size) looks for an exceptional K with F(K) < 0 and
# G(K) < 0: a witness when decide says False is a REFUTATION; no witness when decide says True is reported as
# UNRESOLVED (box) and retried with a larger box for n <= 5.
import sys
import random
from itertools import product
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end
from p11_condition_c import decide
from p11_condition_c_check import deep_cases


def brute(E, F, G, B, rng):
    n = len(E)
    A = [(i, j) for i in range(n) for j in range(n) if i != j for _ in range(-E[i][j])]
    for k in product(range(B + 1), repeat=n):
        if sum(f * c for f, c in zip(F, k)) < 0 and sum(g * c for g, c in zip(G, k)) < 0 \
                and sum(c * c for c in k) - sum(k[s] * k[h] for s, h in A) == 1 and dim_end(k, A, rng) == 1:
            return k
    return None


def main(seed=151):
    rng = random.Random(seed)
    per = {}
    bad = 0
    for branch, E, F, G, expected in deep_cases():
        n = len(E)
        ev = []
        ans = decide(E, F, G, trace=ev)
        rec = per.setdefault(branch, [0, 0, 0, 0, 0])   # cases, trace ok, expected ok, brute agree, unresolved
        rec[0] += 1
        rec[1] += branch in ev
        rec[2] += ans == expected
        B = {3: 6, 4: 5, 5: 4, 6: 3}.get(n, 2)
        w = brute(E, F, G, B, rng)
        if ans and w is None and n <= 5:
            w = brute(E, F, G, B + 3, rng)
        if (w is not None) == ans:
            rec[3] += 1
        elif w is not None:
            bad += 1
            print('REFUTATION', branch, 'n =', n, 'E =', E, 'F =', F, 'G =', G, 'witness', w, flush=True)
        else:
            rec[4] += 1
            print('UNRESOLVED', branch, 'n =', n, 'E =', E, 'F =', F, 'G =', G, flush=True)
        if branch not in ev or ans != expected:
            print('BRANCH/EXPECTED MISMATCH', branch, ev, ans, expected, flush=True)
    for branch, (c, t, e, a, u) in sorted(per.items()):
        print('%-32s cases %3d  trace %3d  expected %3d  brute-consistent %3d  unresolved %3d' % (branch, c, t, e, a, u))
    print('refutations: %d' % bad)


if __name__ == '__main__':
    main()
