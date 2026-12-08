#!/usr/bin/env python3
"""Known invariants of the singularities whose divides we build: Milnor number mu, number of branches r,
delta = (mu + r - 1)/2 (Milnor), and the characteristic polynomial of the monodromy Delta(t) (= one-variable
Alexander polynomial), as {m: multiplicity of Phi_m}.  Sources: Brieskorn/Milnor-Orlik formula
(t^L-1)^d (t-1)/((t^a-1)(t^b-1)) for x^a + y^b; Casals arXiv:2608.12484 Table tab:main (mu <= 16) and eq. (D)."""
from math import gcd
import sympy
from sympy import cyclotomic_poly, symbols, factor_list, Poly

t = symbols('t')


def _cyc(expr):
    out = {}
    c, facs = factor_list(sympy.expand(expr), t)
    for f, e in facs:
        f = Poly(f, t)
        for m in range(1, 500):
            if sympy.totient(m) == f.degree() and Poly(cyclotomic_poly(m, t), t) in (f, -f):
                out[m] = out.get(m, 0) + e
                break
        else:
            raise ValueError('not cyclotomic')
    return out


def brieskorn_cyc(a, b):
    d = gcd(a, b); L = a * b // d
    return _cyc(sympy.cancel((t ** L - 1) ** d * (t - 1) / ((t ** a - 1) * (t ** b - 1))))


def sing(key):
    """key: ('QH', a, b) for x^a + y^b; ('A', n); ('D', n); ('E', n); or a name from TABLE."""
    if key[0] == 'QH':
        a, b = key[1], key[2]
        mu = (a - 1) * (b - 1); r = gcd(a, b)
        return dict(name='x^%d+y^%d' % (a, b), mu=mu, r=r, delta=(mu + r - 1) // 2, alex=brieskorn_cyc(a, b))
    if key[0] == 'A':
        n = key[1]
        d = sing(('QH', n + 1, 2)); d['name'] = 'A%d' % n; return d
    if key[0] == 'D':
        k = key[1]
        mu = k; r = 3 if k % 2 == 0 else 2
        alex = _cyc((t - 1) * (t ** (k - 1) + (-1 if k % 2 == 0 else 1)))
        return dict(name='D%d' % k, mu=mu, r=r, delta=(mu + r - 1) // 2, alex=alex)
    if key[0] == 'E':
        n = key[1]
        if n == 6:
            d = sing(('QH', 4, 3))
        elif n == 8:
            d = sing(('QH', 5, 3))
        elif n == 7:
            d = dict(mu=7, r=2, delta=4, alex={1: 1, 9: 1})
        d['name'] = 'E%d' % n; return d
    if key[0] in TABLE:
        mu, r, alex = TABLE[key[0]]
        return dict(name=key[0], mu=mu, r=r, delta=(mu + r - 1) // 2, alex=alex)
    raise KeyError(key)


# selected rows of Casals' Table tab:main (name: (mu, branches, Delta as {m: e}))
TABLE = {
    'X9': (9, 4, {1: 3, 2: 2, 4: 2}),
    'J10': (10, 3, {1: 2, 2: 2, 3: 1, 6: 2}),
    'Y11_T255': (11, 2, {1: 1, 2: 2, 10: 2}),       # Y^1_{1,1} = T_{2,5,5}: two transversal cusps
    'W12': (12, 1, {10: 1, 20: 1}),
    'W10_x4y6': (15, 2, {1: 1, 3: 1, 4: 1, 6: 1, 12: 2}),   # W_{1,0} = x^4 + y^6
    'Wstar11': (16, 1, {12: 1, 26: 1}),                # W^*_{1,1}: Puiseux (4; 6, 7)
    'D11': (11, 2, {1: 1, 4: 1, 20: 1}), 'Z11': (11, 2, {1: 1, 3: 1, 15: 1}),
    'D12': (12, 3, {1: 2, 11: 1}), 'Z12': (12, 3, {1: 2, 11: 1}),
}
