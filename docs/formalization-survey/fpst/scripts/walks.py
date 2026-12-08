#!/usr/bin/env python3
"""Numerical check (NOT a proof) of the invariance of Casals' graded Euler matrix along graded mutations
(FPA's EULER-NOTE Theorem A / Casals Prop. 3.12): random walks of left graded mutations (Casals Def. 2.13,
balanced 2-cycle cancellation) starting from (a) Casals' plabic fences with the descent grading d_G, (b) divide
quivers with Casals' grading d_D (plus -> minus arrows of degree 1).  At every step we record
  * whether all 2-cycles created by the pre-mutation cancel in balanced pairs (degree sum 1), i.e. whether the
    graded mutation is a graded lift of the quiver mutation mu_k;
  * det E(t) (normalised) and the invariant factors of coker E(t) over Q[t] and F_2[t], F_3[t].
Usage: python3 walks.py [walks] [steps]   -> ../data/walks.json
"""
import json, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fences as fen
import euler
from qutil import mutate

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')


def invariants(G, n):
    d = euler.det_E(G, n)
    return dict(det=str(d.as_expr()), Q=euler.invariant_factors(G, n), F2=euler.invariant_factors(G, n, 2),
                F3=euler.invariant_factors(G, n, 3))


def walk(name, B, G, walks, steps, seed):
    n = len(B)
    rng = random.Random(seed)
    base = invariants(G, n)
    stats = dict(name=name, n=n, walks=walks, steps=steps, balanced_steps=0, unbalanced_steps=0,
                 det_changes=0, Q_changes=0, F2_changes=0, F3_changes=0, quiver_mismatch=0, base=base)
    for w in range(walks):
        H = dict(G); Bc = [r[:] for r in B]
        for s in range(steps):
            k = rng.randrange(n)
            H, ok = fen.graded_mutate(H, n, k)
            Bc = mutate(Bc, k)
            if not ok:
                stats['unbalanced_steps'] += 1
                break
            stats['balanced_steps'] += 1
            if euler.B_of(H, n) != Bc:
                stats['quiver_mismatch'] += 1
            if s % 5 == 4 or s == steps - 1:
                inv = invariants(H, n)
                for key, tag in (('det', 'det_changes'), ('Q', 'Q_changes'), ('F2', 'F2_changes'),
                                 ('F3', 'F3_changes')):
                    if inv[key] != base[key]:
                        stats[tag] += 1
    return stats


def main(walks=12, steps=25):
    import catalogue as cat
    items = []
    for p, q in [(2, 5), (3, 4), (3, 5), (4, 4), (3, 6), (4, 5)]:
        B, G = fen.fence_graded(fen.torus_word(p, q))
        items.append(('fence T(%d,%d)' % (p, q), B, G))
    for nm, w in [('fence D11', [1] * 9 + [2, 1, 1, 2]), ('fence Z11', [1, 2] * 4 + [3, 2, 1, 1, 2, 3]),
                  ('fence D12', [1, 2] * 3 + [1] * 8), ('fence Z12', [1, 2, 3] * 4 + [1, 2, 2])]:
        B, G = fen.fence_graded(w)
        items.append((nm, B, G))
    import generators as gen
    for a, b, c in [(4, 3, 0), (5, 3, 1), (5, 4, 0), (4, 4, 0), (4, 4, 1), (6, 3, 0)]:
        D = gen.lissajous(a, b, c)
        items.append(('divide ' + D.name, D.B, euler.graded_from_divide(D)))
    out = []
    for i, (nm, B, G) in enumerate(items):
        st = walk(nm, B, G, walks, steps, seed=17 + i)
        print(json.dumps({k: v for k, v in st.items() if k != 'base'}), flush=True)
        out.append(st)
    json.dump(out, open(os.path.join(DATA, 'walks.json'), 'w'), indent=0)


if __name__ == '__main__':
    main(*(int(x) for x in sys.argv[1:]))
