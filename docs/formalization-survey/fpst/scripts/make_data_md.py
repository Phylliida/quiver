#!/usr/bin/env python3
"""Assemble the machine-generated tables of ../DATA.md from ../data/*.json (catalogue checks, deciders,
NO-certificate search, QH pairs, graded walks).  Prints Markdown to stdout."""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qutil import cartan_det, is_acyclic, rank
from singularities import sing

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')


def load(name):
    p = os.path.join(DATA, name)
    return json.load(open(p)) if os.path.exists(p) else None


def cyc_str(d):
    if d is None:
        return '-'
    return ''.join('Φ%d%s' % (m, '' if e == 1 else '^%d' % e) for m, e in sorted(d.items(), key=lambda x: int(x[0])))


def tree_type(B):
    """Name of an acyclic quiver's underlying graph if it is a Dynkin tree (by edges, degrees, cartan det)."""
    n = len(B)
    edges = sum(1 for i in range(n) for j in range(i) if B[i][j] != 0)
    mult = max((abs(x) for r in B for x in r), default=0)
    if edges != n - 1 or mult > 1:
        return 'not a simply-laced tree (cartan det %d)' % cartan_det(B)
    deg = sorted(sum(1 for j in range(n) if B[i][j]) for i in range(n))
    d = cartan_det(B)
    if n == 1:
        return 'A1'
    if max(deg) <= 2:
        return 'A%d' % n
    if d == 4:
        return 'D%d' % n
    if d == 9 - n and n in (6, 7, 8):
        return 'E%d' % n
    return 'tree, cartan det %d' % d


def main():
    chk = load('catalogue.json')
    dec = load('deciders.json')
    nocert = load('no_certificates.json') or {}
    rep_of = {}
    for rep, d in dec.items():
        for m in d['members']:
            rep_of[m] = rep
    # per singularity
    groups = {}
    for e in chk['entries']:
        key = tuple(e['sing']) if e['sing'] else ('(none)',)
        groups.setdefault(key, []).append(e)
    print('| singularity | μ | r | δ | Δ(t) | quivers (classes up to iso/reversal) | det E(t)=Δ | mutation-acyclic | acyclic representative |')
    print('|---|---|---|---|---|---|---|---|---|')
    def sortkey(k):
        if k[0] == '(none)':
            return (999, '')
        try:
            S = sing(k)
            return (S['mu'], S['name'])
        except Exception:
            return (998, str(k))
    for key in sorted(groups, key=sortkey):
        es = groups[key]
        if key[0] == '(none)':
            name, mu, r, delta, alex = 'non-algebraic / knot (no singularity)', '-', '-', '-', None
        else:
            S = sing(key)
            name, mu, r, delta, alex = S['name'], S['mu'], S['r'], S['delta'], S['alex']
        classes = sorted({rep_of.get(e['name'], e['name']) for e in es})
        answers = sorted({dec[c]['answer'] for c in classes if c in dec})
        acyc = []
        for c in classes:
            d = dec.get(c)
            if d and d['answer'] == 'YES':
                A = d.get('acyclic') or d.get('path_end')
                if A:
                    acyc.append(tree_type(A))
        alex_ok = all(e.get('alex_ok', True) for e in es)
        no = [c for c in classes if dec.get(c, {}).get('answer') == 'NO']
        und = [c for c in classes if dec.get(c, {}).get('answer') == 'TIMEOUT']
        ma = 'YES' if answers == ['YES'] else ('NO' if no and not und and 'YES' not in answers else
                                                 ('undecided (decider timeout 30 min)' if und and not no else
                                                  '/'.join(answers)))
        print('| %s | %s | %s | %s | %s | %d quivers, %d classes | %s | %s | %s |' % (
            name, mu, r, delta, cyc_str(alex), len(es), len(classes), 'yes' if alex_ok else 'NO',
            ma, ', '.join(sorted(set(acyc))) or '-'))
    print()
    print('Per-quiver data (name, source, size, rank B, class representative, decider answer):')
    print()
    print('| quiver | source | n | rank B | divide (nodes, regions, intervals, circles) | class | decider |')
    print('|---|---|---|---|---|---|---|')
    for e in chk['entries']:
        dv = e.get('divide')
        dvs = '%d, %d, %d, %d' % (dv['nodes'], dv['regions'], dv['intervals'], dv['circles']) if dv else '(fence)'
        c = rep_of.get(e['name'], e['name'])
        print('| %s | %s | %d | %d | %s | %s | %s |' % (e['name'], e['source'], e['n'], e['rankB'], dvs, c,
                                                     dec.get(c, {}).get('answer', '-')))


if __name__ == '__main__':
    main()
