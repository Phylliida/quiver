#!/usr/bin/env python3
"""The catalogue of quivers of divides (and of Casals' plabic fences) used by FPC.

Every entry: dict(name, kind ('divide'|'fence'), source, sing (key for singularities.sing or None), B, colours,
grading G (Casals' d_D for divides, d_G for fences), plus the Divide object (not serialised)).
"""
import re
from fractions import Fraction as Fr
import generators as gen
import pictures as pic
import fences as fen
import euler
from divides import Divide

QH_BY_MU_R = {}
for _a in range(2, 13):
    for _b in range(2, _a + 1):
        from math import gcd as _g
        QH_BY_MU_R.setdefault(((_a - 1) * (_b - 1), _g(_a, _b)), ('QH', _a, _b))


def entry_divide(name, D, source, sing):
    return dict(name=name, kind='divide', source=source, sing=sing, B=D.B, colours=D.colours,
                G=euler.graded_from_divide(D), divide=D)


def entry_fence(name, word, source, sing):
    B, G = fen.fence_graded(word)
    return dict(name=name, kind='fence', source=source, sing=sing, B=B, colours=None, G=G, word=word)


# ------------------------------------------------------------------------------------------------------------------
FIGS = {
    # label: (picture indices or None for all, singularity assignment: function (D, k) -> key or None, options)
    'fig:4-lines': (None, lambda D, k: ('QH', 4, 4), {}),
    'fig:x^4-y^4=0': (None, lambda D, k: ('QH', 4, 4), {'drop_big_circles': 100}),
    'fig:morsification-or-not': ([2], lambda D, k: ('QH', 6, 4), {}),
    'fig:divides-quasihom': (None, 'QH', {}),
    'fig:divides-D5-D6-E7': (None, lambda D, k: {(5, 2): ('D', 5), (6, 3): ('D', 6), (7, 2): ('E', 7)}[_mr(D)], {}),
    'fig:divides-non-quasihom': (None, lambda D, k: ('Wstar11',), {}),
    'fig:divides-two-transversal cusps': (None, lambda D, k: ('Y11_T255',), {}),
    'fig:non-partitions': (None, 'QH', {}),
    'fig:E6-morsifications': (None, lambda D, k: ('E', 6), {}),
    'fig:4-lines-quivers': (None, lambda D, k: ('QH', 4, 4), {}),
    'fig:counterexample-balke-kaenders': (None, lambda D, k: None, {}),
    'fig:divides-lissajous': (None, 'QH', {}),
    'fig:divides-wiring': (None, 'QH', {}),
    'fig:morsifications-An': (None, lambda D, k: ('A', _mr(D)[0]), {}),
    'fig:morsifications-Dn': (None, lambda D, k: ('D', _mr(D)[0]), {}),
    'fig:link-equivalent=>mutation-equivalent': ([0, 1], lambda D, k: ('QH', 8, 4), {}),
    'fig:transforming-into-scannable': ([0, 2, 4, 6, 8, 10], 'QH', {}),
    'fig:isotopic-scanning': (None, lambda D, k: ('E', 6), {}),
    'fig:link-scannable': ([1], lambda D, k: ('E', 6), {}),
}


def _mr(D):
    I = D.invariants()
    return (I['mu'], I['r'])


def figure_entries():
    out = []
    for lab, (idxs, assign, opt) in FIGS.items():
        pics = pic.figure_pictures(lab)
        for k, p in enumerate(pics):
            if idxs is not None and k not in idxs:
                continue
            drop = None
            if 'drop_big_circles' in opt:
                lim = opt['drop_big_circles']
                def drop(pts, closed, kind, lim=lim):
                    if kind != 'circle':
                        return False
                    xs = [q[0] for q in pts]
                    return max(xs) - min(xs) >= lim
            D = pic.divide_of(p, drop=drop, name='%s#%d' % (lab, k))
            key = QH_BY_MU_R[_mr(D)] if assign == 'QH' else assign(D, k)
            out.append(entry_divide('%s#%d' % (lab, k), D, 'FPST ' + lab, key))
    return out


def casals_fig1_entry():
    """Casals arXiv:2608.12484 Fig. 1 (macro \\LissajousFiveFourQuiverPicture in main.tex): divide from tiles and
    the drawn quiver (named coordinates and arrows)."""
    src = open('/home/bepis/math/quiver-mutation/docs/papers/monodromy-plane-curves-2608.12484/main.tex').read()
    src = pic.strip_comments(src)
    boxes = pic.load_boxes(src)
    st = src.index('\\newcommand{\\LissajousFiveFourQuiverPicture}')
    en = src.index('\\end{tikzpicture}', st)
    body = src[st:en]
    P = pic.Picture()
    for m in re.finditer(r'\\node\[dividepiece\] at \(([^)]*)\)\s*\{\\usebox\{\\([A-Za-z]+)\}\}', body):
        x, y = [Fr(v) for v in m.group(1).split(',')]
        w, h, bc = boxes[m.group(2)]
        pic.interpret(bc, boxes, P, (x - w / 2, y - h / 2))
    coords = {m.group(1): tuple(Fr(v) for v in m.group(2).split(','))
              for m in re.finditer(r"\\coordinate\s*\((\w+)\)\s*at\s*\(([^)]*)\);", body)}
    arrows = re.findall(r'\\draw\[qarrow\] \((\w+)\) -- \((\w+)\);', body)
    D = pic.divide_of(P, name='Casals Fig.1')
    names = list(coords)
    idx = pic.match_dots(D, [coords[nm] for nm in names])
    n = len(D.B)
    drawn = [[0] * n for _ in range(n)]
    for a, b in arrows:
        i, j = idx[names.index(a)], idx[names.index(b)]
        drawn[i][j] += 1; drawn[j][i] -= 1
    e = entry_divide('Casals-Fig1-Lissajous(5,4)', D, 'Casals Fig. 1', ('QH', 5, 4))
    e['drawn_B'] = drawn
    e['drawn_matches'] = (drawn == D.B) or (drawn == [[-x for x in r] for r in D.B])
    return e


def generator_entries(max_mu=30):
    out = []
    for a in range(2, 13):
        for b in range(2, a + 1):
            if (a - 1) * (b - 1) > max_mu:
                continue
            for c in (0, 1):
                D = gen.lissajous(a, b, c)
                out.append(entry_divide(D.name, D, 'FPST Def 16.1 (Lissajous)', ('QH', a, b)))
            if a % b == 0:
                for c in (0, 1):
                    D = gen.wiring(a, b, c)
                    out.append(entry_divide(D.name, D, 'FPST Def 16.3 (alternating wiring, b | a)', ('QH', a, b)))
    return out


def ade_entries(nmax=12):
    out = []
    for n in range(1, nmax + 1):
        for nm, D in gen.A_divides(n):
            out.append(entry_divide(nm, D, 'FPST Prop 18.7 / Fig 64', ('A', n)))
    for n in range(4, nmax + 1):
        for nm, D in gen.D_divides(n):
            out.append(entry_divide(nm, D, 'FPST Prop 18.7 / Fig 65', ('D', n)))
    return out


def fence_entries():
    out = []
    for p in range(2, 7):
        for q in range(p, 9):
            if (p - 1) * (q - 1) > 30:
                continue
            out.append(entry_fence('fence T(%d,%d)' % (p, q), fen.torus_word(p, q), 'Casals Def 4.6, torus braid',
                                   ('QH', q, p)))
    words = {'D11': ([1] * 9 + [2, 1, 1, 2], ('D', 11)), 'Z11': ([1, 2] * 4 + [3, 2, 1, 1, 2, 3], ('Z11',)),
             'D12': ([1, 2] * 3 + [1] * 8, ('D', 12)), 'Z12': ([1, 2, 3] * 4 + [1, 2, 2], ('Z12',))}
    for nm, (w, key) in words.items():
        out.append(entry_fence('fence %s (Casals Ex. 7.3/7.4)' % nm, w, 'Casals §7.2', key))
    kal = {'13n981': [1] * 3 + [2] * 3 + [1] * 2 + [3] + [2] * 2 + [3],
           '13n1104': [1] * 3 + [2] * 2 + [1] * 2 + [3] + [2] * 3 + [3] * 2}
    for nm, w in kal.items():
        out.append(entry_fence('fence %s (Casals Rem. 7.6, Kalman)' % nm, w, 'Casals §7.3', None))
    return out


def all_entries():
    return generator_entries() + ade_entries() + figure_entries() + [casals_fig1_entry()] + fence_entries()
