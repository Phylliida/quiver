# Coordinator check (2026-12-20): numerical evidence for the divisibility lemma ("every F-active vertex v has an
# F-negative exceptional witness with dimension one at v"). Random acyclic quivers with 3-4 vertices, multiplicities
# <= 3, random rows F; exceptional vectors with entries <= B found by q = 1 and generic End = 1. Reports any vertex
# that is active within the bound but has no dimension-one witness within the bound (a bound artefact or a
# counterexample, to be inspected).
import sys
import random
from itertools import product
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from p11_mixed_indep_check import dim_end


def main(trials=40, B=5, seed=7):
    rng = random.Random(seed)
    flagged = 0
    for t in range(trials):
        n = rng.choice([3, 4])
        arrows = []
        for i in range(n):
            for j in range(i + 1, n):
                arrows += [(i, j)] * rng.choice([0, 0, 1, 1, 2, 3])
        if not arrows:
            continue
        F = [rng.randint(-2, 2) for _ in range(n)]
        q = lambda k: sum(x * x for x in k) - sum(k[s] * k[h] for s, h in arrows)
        exc = [k for k in product(range(B + 1), repeat=n)
               if any(k) and q(k) == 1 and sum(F[i] * k[i] for i in range(n)) < 0 and dim_end(k, arrows, rng) == 1]
        for v in range(n):
            meets = [k for k in exc if k[v] > 0]
            if meets and not any(k[v] == 1 for k in meets):
                flagged += 1
                print('FLAG trial', t, 'n', n, 'arrows', arrows, 'F', F, 'v', v, 'witnesses', sorted(meets, key=sum)[:4])
    print('trials', trials, 'flagged vertices', flagged)


if __name__ == '__main__':
    main()
