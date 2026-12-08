#!/usr/bin/env python3
"""Quivers of divides (Fomin-Pylyavskyy-Shustin-Thurston, arXiv:1711.10598, Defs 3.1 and 4.2), exactly.

A divide is given as a finite set of polylines in the plane with rational (Fraction or int) vertices: open
polylines (immersed intervals; their two endpoints are the points on the boundary of the ambient disk) and closed
polylines (immersed circles).  Everything below is exact rational arithmetic (no floating point):

  1. the planar arrangement of the polylines (all segment intersections, exact);
  2. the cell structure of the body I(D): nodes (degree-4 points), 1-cells (maximal arcs between nodes), regions
     (bounded faces; they must not touch a free end);
  3. the A'Campo-Gusein-Zade diagram AGamma(D) (FPST Def 3.1): one vertex per node and per region; one edge per
     1-cell separating two regions; for each region R, one edge to a node v per corner of R at v (the "k distinct
     ways" of Def 3.1 are the corners of the boundary walk of R);
  4. the region signs (+/-): adjacent regions get opposite signs, non-adjacent regions sharing a node (opposite
     quadrants) get equal signs (checked for consistency);
  5. the quiver Q(D) (FPST Def 4.2): orient node -> (+) -> (-) -> node.  Output: skew-symmetric integer matrix
     B (b_ij = #arrows i->j - #arrows j->i) and the colouring ('o' node, '+', '-').

Also computed: interval/circle branches (following straight through nodes), so mu = nodes + regions,
r = #intervals + 2 #circles, delta = nodes + #circles (FPST Prop 2.6, 2.7, Lemma 4.5), and the checks of FPST
Prop 4.7 (mu = n, r = n - rank B + 1, delta = n - rank B / 2).
"""
from fractions import Fraction as Fr
from functools import cmp_to_key
from collections import defaultdict


# ---------------------------------------------------------------------------------------------------------------
# exact plane geometry
# ---------------------------------------------------------------------------------------------------------------

def _F(p):
    return (Fr(p[0]), Fr(p[1]))


def cross(ax, ay, bx, by):
    return ax * by - ay * bx


def _half(dx, dy):
    return 0 if (dy > 0 or (dy == 0 and dx > 0)) else 1


def angle_cmp(a, b):
    """Compare directions a=(dx,dy), b by counterclockwise angle in [0, 2pi)."""
    ha, hb = _half(*a), _half(*b)
    if ha != hb:
        return -1 if ha < hb else 1
    c = cross(a[0], a[1], b[0], b[1])
    return -1 if c > 0 else (1 if c < 0 else 0)


class DivideError(Exception):
    pass


class Divide:
    """A divide given by polylines.  curves: list of (points, closed) with points a list of (x, y)."""

    def __init__(self, curves, name=''):
        self.name = name
        self.curves = []
        for pts, closed in curves:
            pts = [_F(p) for p in pts]
            q = [pts[0]]
            for p in pts[1:]:
                if p != q[-1]:
                    q.append(p)
            if closed and q[0] == q[-1]:
                q = q[:-1]
            if len(q) < 2:
                continue
            self.curves.append((q, closed))
        self._build()

    # -- arrangement ---------------------------------------------------------------------------------------------
    def _build(self):
        segs = []                                   # (p, q, curve index, segment index)
        for ci, (pts, closed) in enumerate(self.curves):
            m = len(pts)
            rng = range(m) if closed else range(m - 1)
            for si in rng:
                segs.append((pts[si], pts[(si + 1) % m], ci, si))
        self.segs = segs
        on = [dict() for _ in segs]                 # segment -> {param t: point}
        for k, (p, q, _, _) in enumerate(segs):
            on[k][Fr(0)] = p
            on[k][Fr(1)] = q
        # spatial hashing of bounding boxes
        xs = [s[0][0] for s in segs] + [s[1][0] for s in segs]
        ys = [s[0][1] for s in segs] + [s[1][1] for s in segs]
        span = max(max(xs) - min(xs), max(ys) - min(ys), Fr(1))
        cell = span / max(1, int(len(segs) ** 0.5))
        x0, y0 = min(xs), min(ys)
        grid = defaultdict(list)
        for k, (p, q, _, _) in enumerate(segs):
            i0 = int((min(p[0], q[0]) - x0) / cell); i1 = int((max(p[0], q[0]) - x0) / cell)
            j0 = int((min(p[1], q[1]) - y0) / cell); j1 = int((max(p[1], q[1]) - y0) / cell)
            for i in range(i0, i1 + 1):
                for j in range(j0, j1 + 1):
                    grid[(i, j)].append(k)
        tested = set()
        for lst in grid.values():
            for a in range(len(lst)):
                for b in range(a + 1, len(lst)):
                    k, l = lst[a], lst[b]
                    if (k, l) in tested:
                        continue
                    tested.add((k, l))
                    self._intersect(k, l, on)
        # vertices and edges
        vid = {}
        self.pts = []
        def V(p):
            if p not in vid:
                vid[p] = len(self.pts); self.pts.append(p)
            return vid[p]
        edges = set()
        for k in range(len(segs)):
            ts = sorted(on[k])
            for t0, t1 in zip(ts, ts[1:]):
                a, b = V(on[k][t0]), V(on[k][t1])
                if a == b:
                    continue
                e = (min(a, b), max(a, b))
                if e in edges:
                    raise DivideError('overlapping segments at %s' % (self.pts[a],))
                edges.add(e)
        self.edges = sorted(edges)
        nb = defaultdict(list)
        for a, b in self.edges:
            nb[a].append(b); nb[b].append(a)
        self.nb = {}
        for v, lst in nb.items():
            pv = self.pts[v]
            lst.sort(key=cmp_to_key(lambda u, w: angle_cmp((self.pts[u][0] - pv[0], self.pts[u][1] - pv[1]),
                                                           (self.pts[w][0] - pv[0], self.pts[w][1] - pv[1]))))
            self.nb[v] = lst
        for v, lst in self.nb.items():
            if len(lst) not in (1, 2, 4):
                raise DivideError('vertex of degree %d at %s' % (len(lst), self.pts[v]))
        self._connected_check()
        self._faces()
        self._cells()

    def _intersect(self, k, l, on):
        p1, p2, ck, sk = self.segs[k]
        q1, q2, cl, sl = self.segs[l]
        rx, ry = p2[0] - p1[0], p2[1] - p1[1]
        sx, sy = q2[0] - q1[0], q2[1] - q1[1]
        d = cross(rx, ry, sx, sy)
        wx, wy = q1[0] - p1[0], q1[1] - p1[1]
        if d == 0:
            if cross(wx, wy, rx, ry) != 0:
                return                                   # parallel, disjoint
            # collinear: allow only a common endpoint
            rr = rx * rx + ry * ry
            t0 = (wx * rx + wy * ry) / rr
            t1 = ((q2[0] - p1[0]) * rx + (q2[1] - p1[1]) * ry) / rr
            lo, hi = min(t0, t1), max(t0, t1)
            if hi < 0 or lo > 1:
                return
            if hi == 0 or lo == 1:
                return                                   # touching at an endpoint
            raise DivideError('collinear overlap near %s' % (p1,))
        t = cross(wx, wy, sx, sy) / d
        u = cross(wx, wy, rx, ry) / d
        if 0 <= t <= 1 and 0 <= u <= 1:
            P = (p1[0] + t * rx, p1[1] + t * ry)
            on[k][t] = P
            on[l][u] = P

    def _connected_check(self):
        if not self.nb:
            raise DivideError('empty divide')
        start = next(iter(self.nb)); seen = {start}; st = [start]
        while st:
            v = st.pop()
            for w in self.nb[v]:
                if w not in seen:
                    seen.add(w); st.append(w)
        if len(seen) != len(self.nb):
            raise DivideError('the union of the branches is not connected (FPST (D5))')

    # -- faces ---------------------------------------------------------------------------------------------------
    def _faces(self):
        self.face_of = {}                              # half-edge (u, v) -> face id (face on its left)
        self.face_walk = []
        for a, b in self.edges:
            for h in ((a, b), (b, a)):
                if h in self.face_of:
                    continue
                fid = len(self.face_walk); walk = []
                g = h
                while g not in self.face_of:
                    self.face_of[g] = fid; walk.append(g)
                    u, v = g
                    lst = self.nb[v]; i = lst.index(u)
                    g = (v, lst[(i - 1) % len(lst)])
                if g != h:
                    raise DivideError('face walk did not close')
                self.face_walk.append(walk)
        self.face_area = []
        for walk in self.face_walk:
            A = Fr(0)
            for u, v in walk:
                (x1, y1), (x2, y2) = self.pts[u], self.pts[v]
                A += x1 * y2 - x2 * y1
            self.face_area.append(A / 2)
        self.deg = {v: len(l) for v, l in self.nb.items()}
        self.regions = [f for f, A in enumerate(self.face_area) if A > 0]
        for f in self.regions:
            if any(self.deg[v] == 1 for (u, v) in self.face_walk[f]):
                raise DivideError('a free end lies inside a bounded face (not a divide in a disk)')
        outer = [f for f, A in enumerate(self.face_area) if A <= 0]
        if len(outer) != 1:
            raise DivideError('expected exactly one unbounded face, got %d' % len(outer))
        self.outer = outer[0]

    # -- cells, AG diagram, quiver -------------------------------------------------------------------------------
    def _cells(self):
        deg = self.deg
        self.nodes = sorted(v for v in self.nb if deg[v] == 4)
        self.free_ends = sorted(v for v in self.nb if deg[v] == 1)
        # arcs: maximal paths through degree-2 vertices
        used = set(); arcs = []
        def walk_from(h):
            path = [h]
            while deg[path[-1][1]] == 2:
                u, v = path[-1]
                w = self.nb[v][0] if self.nb[v][1] == u else self.nb[v][1]
                path.append((v, w))
                if path[-1] == h:
                    break
            return path
        for v in self.nb:
            if deg[v] == 2:
                continue
            for w in self.nb[v]:
                h = (v, w)
                if h in used:
                    continue
                path = walk_from(h)
                for g in path:
                    used.add(g); used.add((g[1], g[0]))
                arcs.append(path)
        for a, b in self.edges:                          # closed loops without nodes
            if (a, b) not in used:
                path = walk_from((a, b))
                for g in path:
                    used.add(g); used.add((g[1], g[0]))
                arcs.append(path)
        self.arcs = arcs
        reg = set(self.regions)
        self.one_cells = []                                # (left face, right face)
        for path in arcs:
            s, t = path[0][0], path[-1][1]
            closed_loop = (path[-1][1] == path[0][0] and deg[s] == 2)
            if closed_loop or (deg[s] == 4 and deg[t] == 4):
                h = path[0]
                self.one_cells.append((self.face_of[h], self.face_of[(h[1], h[0])]))
        # corners
        self.corners = defaultdict(int)                    # (region, node) -> multiplicity
        for f in self.regions:
            walk = self.face_walk[f]
            for (u, v) in walk:
                if deg[v] == 4:
                    self.corners[(f, v)] += 1
        # signs of regions
        rel = defaultdict(list)                             # region -> [(region, parity)]
        for (fl, fr) in self.one_cells:
            if fl in reg and fr in reg:
                if fl == fr:
                    raise DivideError('a 1-cell has the same region on both sides')
                rel[fl].append((fr, 1)); rel[fr].append((fl, 1))
        for v in self.nodes:
            lst = self.nb[v]
            sect = [self.face_of[(v, w)] for w in lst]      # sector between e_i and e_{i+1}
            for i in (0, 1):
                f, g = sect[i], sect[i + 2]
                if f in reg and g in reg and f != g:
                    rel[f].append((g, 0)); rel[g].append((f, 0))
        sign = {}
        comps = 0
        for f0 in self.regions:
            if f0 in sign:
                continue
            comps += 1
            sign[f0] = 0; st = [f0]
            while st:
                f = st.pop()
                for g, par in rel[f]:
                    s = sign[f] ^ par
                    if g in sign:
                        if sign[g] != s:
                            raise DivideError('inconsistent region signs')
                    else:
                        sign[g] = s; st.append(g)
        if comps > 1:
            raise DivideError('region sign relations are not connected (%d classes)' % comps)
        self.sign = sign
        # branches: follow straight through nodes
        usedh = set(); n_int = 0; n_circ = 0
        def step(h):
            u, v = h
            lst = self.nb[v]
            if deg[v] == 2:
                return (v, lst[0] if lst[1] == u else lst[1])
            if deg[v] == 4:
                return (v, lst[(lst.index(u) + 2) % 4])
            return None
        for v in self.free_ends:
            h = (v, self.nb[v][0])
            if h in usedh:
                continue
            n_int += 1
            while h is not None:
                usedh.add(h); usedh.add((h[1], h[0]))
                h = step(h)
        for a, b in self.edges:
            if (a, b) in usedh:
                continue
            n_circ += 1
            h = (a, b)
            while h not in usedh:
                usedh.add(h); usedh.add((h[1], h[0]))
                h = step(h)
        self.n_intervals, self.n_circles = n_int, n_circ
        if len(self.free_ends) != 2 * n_int:
            raise DivideError('free ends do not pair into intervals')
        # Lemma 4.5 (FPST lem:euler-D): nu = rho + iota - 1  (unless D is a single hyperbolic node: still holds)
        nu, rho = len(self.nodes), len(self.regions)
        if nu != rho + n_int - 1 and not (n_int == 0 and nu == 0 and rho == 1):
            raise DivideError('Euler relation nu = rho + iota - 1 fails: nu=%d rho=%d iota=%d' % (nu, rho, n_int))
        self._quiver()

    def _quiver(self):
        plus = [f for f in self.regions if self.sign[f] == 0]
        minus = [f for f in self.regions if self.sign[f] == 1]
        # normalise: more (+) than (-)? keep as is; the global swap reverses all arrows (FPST Def 4.1)
        order = [('o', v) for v in self.nodes] + [('+', f) for f in plus] + [('-', f) for f in minus]
        idx = {x: i for i, x in enumerate(order)}
        n = len(order)
        B = [[0] * n for _ in range(n)]
        deg1 = [[0] * n for _ in range(n)]                # number of plus->minus arrows (degree-1 arrows)
        def arrow(i, j, m=1):
            B[i][j] += m; B[j][i] -= m
        for (f, v), m in self.corners.items():
            if self.sign[f] == 0:
                arrow(idx[('o', v)], idx[('+', f)], m)      # node -> plus
            else:
                arrow(idx[('-', f)], idx[('o', v)], m)      # minus -> node
        reg = set(self.regions)
        for (fl, fr) in self.one_cells:
            if fl in reg and fr in reg:
                a, b = (fl, fr) if self.sign[fl] == 0 else (fr, fl)
                arrow(idx[('+', a)], idx[('-', b)])
                deg1[idx[('+', a)]][idx[('-', b)]] += 1
        self.B = B
        self.colours = [c for c, _ in order]
        self.order = order
        self.deg1 = deg1

    # -- invariants ----------------------------------------------------------------------------------------------
    def invariants(self):
        nu, rho = len(self.nodes), len(self.regions)
        mu = nu + rho
        r = self.n_intervals + 2 * self.n_circles
        delta = nu + self.n_circles
        rk = rank(self.B)
        n = len(self.B)
        return dict(nodes=nu, regions=rho, intervals=self.n_intervals, circles=self.n_circles,
                    mu=mu, r=r, delta=delta, rankB=rk,
                    fpst48_ok=(n == mu and n - rk + 1 == r and 2 * n - rk == 2 * delta),
                    milnor_ok=(mu == 2 * delta - r + 1))


def rank(M):
    A = [[Fr(x) for x in r] for r in M]
    n = len(A); m = len(A[0]) if n else 0; rk = 0
    for c in range(m):
        p = next((i for i in range(rk, n) if A[i][c] != 0), None)
        if p is None:
            continue
        A[rk], A[p] = A[p], A[rk]
        for i in range(n):
            if i != rk and A[i][c] != 0:
                f = A[i][c] / A[rk][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[rk])]
        rk += 1
    return rk


# ---------------------------------------------------------------------------------------------------------------
# rational sampling of curves (exact points)
# ---------------------------------------------------------------------------------------------------------------

def qbezier(p0, p1, p2, N=24):
    """Exact rational points of the quadratic Bezier curve at t = k/N."""
    p0, p1, p2 = _F(p0), _F(p1), _F(p2)
    out = []
    for k in range(N + 1):
        t = Fr(k, N); s = 1 - t
        out.append((s * s * p0[0] + 2 * s * t * p1[0] + t * t * p2[0],
                    s * s * p0[1] + 2 * s * t * p1[1] + t * t * p2[1]))
    return out


def circle(c, r, N=48):
    """Exact rational points on the circle (rational parametrisation), as a closed polygon."""
    c = _F(c); r = Fr(r)
    pts = []
    # u = tan(theta/2) rational on a symmetric grid, plus the antipode
    us = [Fr(k, N // 4) for k in range(-(N // 4) + 1, N // 4 + 1)]
    for u in us:                                       # theta in (-pi/2, pi/2]
        x = (1 - u * u) / (1 + u * u); y = 2 * u / (1 + u * u)
        pts.append((x, y))
    # theta in (pi/2, 3pi/2]: rotate by pi
    pts = pts + [(-x, -y) for (x, y) in pts]
    pts = [(c[0] + r * x, c[1] + r * y) for (x, y) in pts]
    return pts


def ellipse(c, a, b, N=48):
    c = _F(c)
    return [(c[0] + Fr(a) * (x - c[0]) / 1, c[1] + Fr(b) * (y - c[1])) for (x, y) in circle(c, 1, N)]
