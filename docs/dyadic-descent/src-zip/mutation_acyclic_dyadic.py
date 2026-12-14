#!/usr/bin/env python3
"""Polynomial-time mutation-acyclicity by dyadic priority sweeps.

    python3 mutation_acyclic_dyadic.py '[[0,1,-5],[-1,0,2],[5,-2,0]]'
    python3 mutation_acyclic_dyadic.py --upper 1,-5,2

The input is an integral skew-symmetric matrix, with B[i][j] > 0 for i -> j.
See writeup/dyadic-descent.pdf. The sibling module supplies exact polynomial
arithmetic, graph operations and the winding-order construction.
"""

import argparse
import json
from fractions import Fraction

if __package__:
    from . import mutation_acyclic as ma
else:
    import mutation_acyclic as ma


class _MorePrecision(Exception):
    """A rounded height or a comparison needs a narrower interval."""


class _Obstruction(Exception):
    """A necessary condition for a positive real-root frame failed."""


class _Frame:
    """Heights and symmetric contacts use persistent labels. Only slots move."""

    def __init__(self, U, weights, error):
        self.order = list(range(len(U)))
        self.h = list(map(abs, weights))
        self.err = [error] * len(U)
        if min(self.h, default=1) <= error:
            raise _MorePrecision
        signs = [1 if x > 0 else -1 for x in weights]
        self.G = [[signs[i] * signs[j] * c for j, c in enumerate(row)]
                  for i, row in enumerate(ma.sym(U))]

    def shorter(self, i, j):
        """Choose the shorter endpoint of a positive pair and check its gap."""
        x, y = sorted((i, j), key=self.h.__getitem__)
        a, b = self.h[x], self.h[y]
        e, f = self.err[x], self.err[y]
        c = self.G[x][y]
        if b - a <= e + f:
            # The spectral row vanishes on the radical. Equal contact rows
            # would force a true tie on this positive pair at every precision.
            if e and self.G[x] == self.G[y]:
                raise _Obstruction
            raise _MorePrecision
        if a*a + b*b <= c*a*b:
            if (a+e)**2 + (b+f)**2 <= c*(a-e)*(b-f):
                raise _Obstruction
            raise _MorePrecision
        return x, y

    def cross(self, i, j):
        """Update a positive pair. Return True as soon as a height loses a bit."""
        x, y = self.shorter(i, j)
        a, b = self.h[x], self.h[y]
        c = self.G[x][y]
        # New roots in label order are p*x + q*y and r*x + s*y.
        if c == 2 and b < 2*a:
            k = a // (b - a)
            p, q, r, s = k + 1, -k, -k - 2, k + 1
            contact = -2
        else:
            sign = 1 if b > c*a else -1
            p, q, r, s = 1, 0, -sign*c, sign
            contact = -sign*c

        e, f = self.err[x], self.err[y]
        self.err[x] = abs(p)*e + abs(q)*f
        self.err[y] = abs(r)*e + abs(s)*f
        self.h[x], self.h[y] = p*a + q*b, r*a + s*b
        if self.h[x] <= self.err[x] or self.h[y] <= self.err[y]:
            raise _MorePrecision

        for z in self.order:
            if z != x and z != y:
                u, v = self.G[x][z], self.G[y][z]
                self.G[x][z] = self.G[z][x] = p*u + q*v
                self.G[y][z] = self.G[z][y] = r*u + s*v
        self.G[x][y] = self.G[y][x] = contact
        return self.h[x].bit_length() < a.bit_length() or self.h[y].bit_length() < b.bit_length()

    def sweep(self, x, y):
        """Walk the shorter endpoint through the other, stopping on a bit loss."""
        traveller, end = self.shorter(x, y)
        pos, goal = self.order.index(traveller), self.order.index(end)
        step = 1 if pos < goal else -1
        while pos != goal:
            neighbor = self.order[pos + step]
            c = self.G[traveller][neighbor]
            if c < 0:
                raise _Obstruction
            self.order[pos], self.order[pos + step] = neighbor, traveller
            if c > 0 and self.cross(traveller, neighbor):
                return True
            pos += step
        return False

    def next_pair(self):
        """Take the first eligible priority, then the closest earlier priority."""
        position = {v: i for i, v in enumerate(self.order)}
        earlier = []
        for y in sorted(self.order, key=lambda v: (self.h[v].bit_length(), v)):
            partners = [x for x in earlier if self.G[x][y] > 0]
            if partners:
                x = min(partners, key=lambda v: abs(position[v] - position[y]))
                return x, y
            earlier.append(y)
        return None

    def reduce(self):
        completed = set()
        while pair := self.next_pair():
            if self.sweep(*pair):
                completed.clear()
            elif pair in completed:
                raise _Obstruction
            else:
                completed.add(pair)
        # The Euler form is upper unitriangular in physical slot order.
        return [[self.G[x][y] if i < j else int(i == j)
                 for j, y in enumerate(self.order)] for i, x in enumerate(self.order)]


def dyadic_descent(U, heights):
    """Return an obtuse Euler matrix, or None if this integer trial fails.

    U is upper unitriangular. The signed heights are on its coordinate vectors.
    A failed trial is conclusive only with the chamber hypothesis in the note.
    """
    if len(U) != len(heights) or any(len(row) != len(U) for row in U):
        raise ValueError('inconsistent dimensions')
    if any(row[i] != 1 or any(row[:i]) for i, row in enumerate(U)):
        raise ValueError('expected an upper unitriangular Euler matrix')
    try:
        return _Frame(U, heights, 0).reduce()
    except (_MorePrecision, _Obstruction):
        return None


# Finite and affine types. Try each possible last vertex in the source game.

def _ancestors(B, vertices, i):
    seen = set()
    todo = [i]
    while todo:
        j = todo.pop()
        for v in vertices:
            if B[v][j] > 0 and v not in seen:
                seen.add(v)
                todo.append(v)
    return seen


def _game(B, vertices, d):
    """Return (matrix, blocking pivot), with None for a missing pivot or matrix."""
    for _ in range(len(B)**3 + 1):
        positive = [v for v in vertices if B[d][v] > 0]
        if not positive:
            return B, None
        for i in positive:
            ancestors = _ancestors(B, vertices, i)
            if all(B[d][v] == 0 for v in ancestors):
                break
        else:
            return B, positive[0]

        # Clear strict ancestors one source at a time, then fire i.
        while ancestors:
            k = next((v for v in vertices if v in ancestors and
                      all(B[v][j] >= 0 for j in vertices)), None)
            if k is None:
                return None, None
            B = ma.mutate(B, k)
            if not _small(B):
                return None, None
            ancestors = _ancestors(B, vertices, i)
        B = ma.mutate(B, i)
        if not _small(B):
            return None, None
    return None, None


def _small(B):
    return all(abs(x) <= 2 for row in B for x in row)


def _extension_succeeds(B):
    if not _small(B):
        return False
    vertices = range(len(B))
    for last in vertices:
        current = B
        others = [i for i in vertices if i != last]
        for k, d in enumerate(others):
            current, blocked = _game(current, others[:k], d)
            if current is None or blocked is not None:
                break
        else:
            current, blocked = _game(current, others, last)
            if blocked is not None:
                rest = [i for i in vertices if i != blocked]
                current, blocked = _game(current, rest, blocked)
            if current is not None and blocked is None and ma.is_acyclic(current):
                return True
    return False


# Wild type. SELECT uses the largest simple real root above one.

def _select(B):
    initial = ma.winding_order(B)
    if initial is None:
        return None
    base = ma.ExactOrder(B, initial, dominance=False)
    if base.type != 'wild':
        return None
    signs = [base.R.sign(p) for p in ma.perron_vectors(base)[0]]
    if 0 in signs:
        return None
    edges = [(i, j) if signs[i] == signs[j] else (j, i)
             for i, j in ma.orientation(B, initial)]
    order = ma.linear_extension(len(B), edges)
    if order is None:
        return None
    selected = ma.ExactOrder(B, order, dominance=False)
    if selected.type == 'wild' and ma.sign_test(selected, selected.lp):
        return selected
    return None


def _heights(order, bits):
    """Round 2**bits times the infinity-normalized beacon to within one unit."""
    rho = order.R
    degree = order.n + 1
    scale = 1 << bits
    work = bits + 8
    # ExactOrder fixes the relative sign. Preserve it under normalization.
    plus, minus = order.lp, order.lm
    a = next(p for p in plus if rho.sign(p))
    b = next(p for p in minus if rho.sign(p))
    a, b = ma.pscale(a, rho.sign(a)), ma.pscale(b, rho.sign(b))
    # Clear the two positive denominators before taking interval bounds.
    pairs = [(rho.reduce(ma.pmul(x, b)), rho.reduce(ma.pmul(y, a)))
             for x, y in zip(plus, minus)]
    while True:
        rho.refine_to(work)
        upper = ma.iroot_ceil(1 << (work*degree + 1), degree)
        t = (Fraction(upper - 1, 1 << work), Fraction(upper, 1 << work))
        bounds = []
        for x, y in pairs:
            lo, hi = ma.iv_mul(t, rho.bounds(x), work)
            left, right = rho.bounds(y)
            bounds.append((lo + left, hi + right))
        size = max(max(-lo, hi) for lo, hi in bounds)
        if size and all(4*scale*(hi - lo) <= size for lo, hi in bounds):
            return [round(scale*lo / size) for lo, hi in bounds]
        work *= 2


def _connected(B):
    if ma.is_acyclic(B) or _extension_succeeds(B):
        return True
    order = _select(B)
    if order is None:
        return False

    n = len(B)
    beta = max(abs(x) for row in B for x in row)
    exponent = (2*n**6 + 6*n**5 + 30*n**4 + 15*n**3 + 3) // 4
    # At this scale the rounded row itself is positive on the hidden simples.
    limit = (2*n).bit_length() + exponent * (n*(1 + beta)).bit_length()
    bits = min(64, limit)
    while True:
        weights = _heights(order, bits)
        try:
            frame = _Frame(order.U, weights, int(bits < limit))
            return ma.is_connected(ma.sym(frame.reduce()))
        except _Obstruction:
            return False
        except _MorePrecision:
            if bits == limit:
                return False
            bits = min(2*bits, limit)


def decide(B):
    """Return True iff an integral skew-symmetric exchange matrix is mutation-acyclic."""
    ma.check_skew(B)
    return all(_connected([[B[i][j] for j in component] for i in component])
               for component in ma.components(B))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('matrix', help='JSON matrix or comma-separated upper triangle')
    parser.add_argument('--upper', action='store_true', help='use upper-triangle input')
    args = parser.parse_args()
    try:
        matrix = (ma.from_upper([int(x) for x in args.matrix.split(',')]) if args.upper
                  else json.loads(args.matrix))
        print('YES' if decide(matrix) else 'NO')
    except (TypeError, ValueError) as exc:
        parser.error(str(exc))
