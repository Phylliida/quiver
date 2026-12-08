#!/usr/bin/env python3
"""Checks of the catalogue against the papers (run: python3 check_catalogue.py; writes ../data/catalogue.json).

For every quiver: size n = mu, r = n - rank B + 1, delta = n - rank B / 2 (FPST Prop 4.7) against the known values
of the singularity; for divides also the divide counts (nodes + regions = mu, intervals + 2 circles = r,
nodes + circles = delta); det E(t) for Casals' grading against the characteristic polynomial of the monodromy.
Drawn quivers: FPST Fig 4.3 (fig:E6-morsifications), Fig 5.1 (fig:4-lines-quivers), Fig 10.6
(fig:link-equivalent=>mutation-equivalent), Fig 7.x (fig:counterexample-balke-kaenders: Q(D1) ~= Q(D2)),
Casals Fig 1; AG diagrams: fig:A3-ACGZ, fig:E6-ACGZ, fig:AG-multiple-edges.
"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import catalogue as cat
import pictures as pic
import euler
from qutil import rank, isomorphism, neg
from singularities import sing

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')


def check_entry(e):
    B = e['B']; n = len(B); rk = rank(B)
    res = dict(name=e['name'], kind=e['kind'], source=e['source'], sing=e['sing'], n=n, rankB=rk,
               r=n - rk + 1, delta2=2 * n - rk)
    if e['kind'] == 'divide':
        I = e['divide'].invariants()
        res['divide'] = {k: I[k] for k in ('nodes', 'regions', 'intervals', 'circles', 'mu', 'r', 'delta')}
        res['fpst48_ok'] = I['fpst48_ok']
    dE = euler.det_E(e['G'], n)
    cyc = euler.cyclotomic_factorisation(dE)
    res['detE'] = str(dE.as_expr()); res['detE_cyc'] = cyc
    if e['sing'] is not None:
        S = sing(tuple(e['sing']))
        res['sing_name'] = S['name']
        res['inv_ok'] = (n == S['mu'] and res['r'] == S['r'] and res['delta2'] == 2 * S['delta'])
        res['alex_ok'] = (cyc == S['alex'])
    return res


def drawn_checks():
    out = []
    for lab in ('fig:E6-morsifications', 'fig:4-lines-quivers'):
        for k, p in enumerate(pic.figure_pictures(lab)):
            D = pic.divide_of(p)
            dots, Bd = pic.drawn_quiver(p)
            idx = pic.match_dots(D, dots)
            n = len(D.B)
            P = [[D.B[idx[a]][idx[b]] for b in range(n)] for a in range(n)]
            same = (Bd == P) or (Bd == neg(P))
            diff = [] if same else [(a, b) for a in range(n) for b in range(a + 1, n)
                                    if Bd[a][b] != -P[a][b] and Bd[a][b] != P[a][b] or
                                    (Bd[a][b] != 0 and (Bd[a][b] == P[a][b]) != (Bd[0 if a else 1] == 0))]
            marks = [d[2] for d in p.dots]
            cols = [D.colours[i] for i in idx]
            marker_ok = all((m == 'nodes') == (c == 'o') for m, c in zip(marks, cols) if m)
            # count disagreeing arrows after choosing the better global orientation
            d1 = sum(1 for a in range(n) for b in range(a + 1, n) if Bd[a][b] != P[a][b])
            d2 = sum(1 for a in range(n) for b in range(a + 1, n) if Bd[a][b] != -P[a][b])
            out.append(dict(figure=lab, picture=k, identical_up_to_reversal=same, arrows_differing=min(d1, d2),
                            markers_match_colours=marker_ok))
    # link-equivalent: pictures 2, 3 are the drawn quivers of the divides 0, 1
    pics = pic.figure_pictures('fig:link-equivalent=>mutation-equivalent')
    for dk, qk in ((0, 2), (1, 3)):
        D = pic.divide_of(pics[dk])
        dots, Bd = pic.drawn_quiver(pics[qk])
        iso = isomorphism(D.B, Bd) or isomorphism(neg(D.B), Bd)
        out.append(dict(figure='fig:link-equivalent=>mutation-equivalent', picture=qk, of_divide=dk,
                        isomorphic_up_to_reversal=iso is not None))
    bk = pic.figure_pictures('fig:counterexample-balke-kaenders')
    D1, D2 = pic.divide_of(bk[0]), pic.divide_of(bk[1])
    out.append(dict(figure='fig:counterexample-balke-kaenders', claim='Q(D1) isomorphic to Q(D2)',
                    holds=(isomorphism(D1.B, D2.B) or isomorphism(neg(D1.B), D2.B)) is not None))
    sw = {'o': 'o', '+': '-', '-': '+'}
    for lab in ('fig:A3-ACGZ', 'fig:E6-ACGZ'):
        for k, p in enumerate(pic.figure_pictures(lab)):
            D = pic.divide_of(p, kinds=('qbezier',))
            dots, cols, A = pic.drawn_ag(p, kinds=('line',))
            idx = pic.match_dots(D, dots)
            n = len(D.B)
            P = [[abs(D.B[idx[a]][idx[b]]) for b in range(n)] for a in range(n)]
            cc = [D.colours[i] for i in idx]
            out.append(dict(figure=lab, picture=k, AG_identical=(A == P),
                            colours_match=(cols == cc or cols == [sw[c] for c in cc])))
    p = pic.figure_pictures('fig:AG-multiple-edges')[0]
    dots, cols, A = pic.drawn_ag(p)
    D = pic.divide_of(pic.figure_pictures('fig:non-partitions')[0])
    absB = [[abs(x) for x in r] for r in D.B]
    ci = {'o': 0, '+': 1, '-': 2}; cs = {'o': 0, '+': 2, '-': 1}
    iso = (isomorphism(absB, A, [ci[c] for c in D.colours], [ci[c] for c in cols]) or
           isomorphism(absB, A, [cs[c] for c in D.colours], [ci[c] for c in cols]))
    out.append(dict(figure='fig:AG-multiple-edges', claim='drawn AG = AG of fig:non-partitions(a) (coloured multigraph)',
                    holds=iso is not None))
    e = cat.casals_fig1_entry()
    out.append(dict(figure='Casals Fig. 1 (Lissajous (5,4))', identical_up_to_reversal=e['drawn_matches']))
    return out


def main():
    os.makedirs(OUT, exist_ok=True)
    entries = cat.all_entries()
    results = [check_entry(e) for e in entries]
    drawn = drawn_checks()
    json.dump(dict(entries=results, drawn=drawn,
                   quivers={e['name']: dict(B=e['B'], colours=e['colours'], sing=e['sing'], kind=e['kind'],
                                            G={'%d,%d' % k: v for k, v in e['G'].items()})
                            for e in entries}),
              open(os.path.join(OUT, 'catalogue.json'), 'w'), indent=0)
    bad = [r for r in results if r.get('sing') is not None and not (r['inv_ok'] and r['alex_ok'])]
    print('entries:', len(results), ' with singularity:', sum(1 for r in results if r.get('sing')),
          ' failing:', len(bad))
    for r in bad:
        print('  FAIL', r['name'], r.get('sing_name'), r['n'], r['r'], r['delta2'], r['detE_cyc'])
    nofpst = [r['name'] for r in results if r['kind'] == 'divide' and not r['fpst48_ok']]
    print('divides failing FPST Prop 4.7 internal check:', nofpst)
    for d in drawn:
        print(' ', d)


if __name__ == '__main__':
    main()
