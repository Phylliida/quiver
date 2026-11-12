import sys, random, itertools
sys.path.insert(0, 'src')
from e19_axis import *

def decide(B, verbose=False):
    """mutation-acyclicity test: returns (set of acyclic classes certified, info)."""
    n = len(B); found = {}; nb = 0; ns = 0
    for o in itertools.permutations(range(n)):
        o = list(o); U = companion(B, o)
        s = sign_test(U)
        if not s: continue
        ns += 1
        r = bo(U)
        if r and 'B' in r:
            nb += 1; found.setdefault(refl_class(r['B']), []).append((o, s[0][:2]))
    return found, dict(sign_pass=ns, both=nb)

def T2b(trials=60, steps=10, seed=3, ns=(4,), W=(2, 3, 5)):
    rnd = random.Random(seed); st = dict(inst=0, yes_right=0, yes_wrong=0, none=0, multi=0)
    for t in range(trials):
        n = rnd.choice(ns); B0 = rand_acyclic(n, rnd.choice(W), rnd)
        U0 = companion(B0, list(range(n)))
        if axis_data(U0) is None: continue
        cls0 = refl_class(B0)
        B = [r[:] for r in B0]; last = -1
        for s in range(rnd.randint(1, steps)):
            k = rnd.choice([x for x in range(n) if x != last]); last = k
            B = mutate(B, k)
        if max(abs(x) for r in B for x in r) > 10**12: continue
        st['inst'] += 1
        found, info = decide(B)
        if not found: st['none'] += 1; print("MISSED", tuple_from_mat(B0), tuple_from_mat(B), info)
        elif set(found) == {cls0}: st['yes_right'] += 1
        else: st['yes_wrong'] += 1; print("WRONG CLASS", tuple_from_mat(B0), tuple_from_mat(B), {k: v[:2] for k, v in found.items()})
    print("T2b n", ns, st)

if __name__ == '__main__':
    T2b(60, 10, 3, (4,))
    T2b(30, 8, 4, (3,))
    T2b(25, 10, 5, (5,))
