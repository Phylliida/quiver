#!/usr/bin/env python3
"""Search for NO-certificates of mutation-acyclicity: a mutation sequence after which some 3-vertex full subquiver
is a cyclic triangle with weights x, y, z >= 2 and x^2 + y^2 + z^2 - xyz <= 4.

Such a triangle is mutation-cyclic (Beineke-Bruestle-Hille, arXiv:math/0612213, Thm 1.2 / Cor.), and full
subquivers of mutation-acyclic quivers are mutation-acyclic (Buan-Marsh-Reiten, Comment. Math. Helv. 83 (2008),
Cor. to Thm 1.4; arXiv:math/0412077).  So a certificate proves that the quiver is not mutation-acyclic.
The certificate (sequence, triple) is re-checked exactly when found.

Usage: python3 no_cert_search.py   (reads ../data/deciders.json, runs the classes that timed out)
"""
import json, os, random, sys, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qutil import mutate, mutate_seq

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')


def markov_triangle(B):
    n = len(B)
    for a, b, c in itertools.combinations(range(n), 3):
        x, y, z = B[a][b], B[b][c], B[c][a]
        if x * y * z == 0:
            continue
        cyclic = (x > 0 and y > 0 and z > 0) or (x < 0 and y < 0 and z < 0)
        if not cyclic:
            continue
        x, y, z = abs(x), abs(y), abs(z)
        if min(x, y, z) >= 2 and x * x + y * y + z * z - x * y * z <= 4:
            return (a, b, c)
    return None


def search(B, tries=4000, maxlen=40, seed=1):
    rng = random.Random(seed)
    n = len(B)
    t = markov_triangle(B)
    if t:
        return [], t
    for _ in range(tries):
        M = B; seq = []
        last = None
        for _ in range(maxlen):
            k = rng.randrange(n)
            if k == last:
                continue
            M = mutate(M, k); seq.append(k); last = k
            if max(abs(x) for r in M for x in r) > 50:
                break
            t = markov_triangle(M)
            if t:
                # shorten: re-check
                M2 = mutate_seq(B, seq)
                assert markov_triangle(M2) == t
                return seq, t
    return None


def main():
    dec = json.load(open(os.path.join(DATA, 'deciders.json')))
    out = {}
    for name, d in dec.items():
        if d['answer'] not in ('TIMEOUT', 'NO'):
            continue
        r = search(d['B'])
        out[name] = None if r is None else dict(seq=r[0], triple=r[1])
        print('%-45s n=%-3d decider=%-8s cert=%s' % (name, d['n'], d['answer'],
                                                     'none found' if r is None else '%d mutations' % len(r[0])),
              flush=True)
    json.dump(out, open(os.path.join(DATA, 'no_certificates.json'), 'w'), indent=0)


if __name__ == '__main__':
    main()
