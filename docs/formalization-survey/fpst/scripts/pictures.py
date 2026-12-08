#!/usr/bin/env python3
"""A small interpreter for the LaTeX picture-mode figures of FPST (arXiv:1711.10598, fpst14.tex).

Each `picture` environment is turned into exact primitives:
  curves : polylines from \\qbezier (sampled at rational t = k/N), \\line, \\circle{d} (rational parametrisation)
  dots   : centres of \\circle*{d}, with the comment marker in force (%nodes, %regions) when known
  arrows : \\vector(dx,dy){len} as (start, end)
Saveboxes (\\savebox{\\name}(w,h)[pos]{...}) are expanded at \\usebox; \\makebox(0,0){...} centres its content
(LaTeX semantics: a (w,h) savebox inside \\makebox(0,0) is shifted by (-w/2, -h/2)).

The divide of a picture is the union of its curves (optionally filtered), passed to divides.Divide; the drawn
quiver is read off from the arrows, matching arrow ends to the nearest dots.
"""
import re
from fractions import Fraction as Fr
from divides import Divide, qbezier, circle

SRC = '/home/bepis/math/quiver-mutation/docs/papers/fpst-morsifications-1711.10598/fpst14.tex'


def num(s):
    return Fr(s.strip())


def strip_comments(text):
    out = []
    for line in text.split('\n'):
        m = re.match(r'^(\s*)%\s*(nodes|regions)\b', line)
        if m:
            out.append('\\FPCMARK{%s}' % m.group(2))
            continue
        # remove comments (unescaped %)
        res = ''; i = 0
        while i < len(line):
            if line[i] == '%' and (i == 0 or line[i - 1] != '\\'):
                break
            res += line[i]; i += 1
        out.append(res)
    return '\n'.join(out)


def read_group(s, i, open_='{', close='}'):
    """s[i] == open_; return (content, index after the matching close)."""
    assert s[i] == open_, (s[i:i + 30])
    depth = 0; j = i
    while j < len(s):
        if s[j] == open_:
            depth += 1
        elif s[j] == close:
            depth -= 1
            if depth == 0:
                return s[i + 1:j], j + 1
        j += 1
    raise ValueError('unbalanced group')


def skip_ws(s, i):
    while i < len(s) and s[i] in ' \t\n\r':
        i += 1
    return i


def read_pair(s, i):
    i = skip_ws(s, i)
    c, j = read_group(s, i, '(', ')')
    a, b = c.split(',')
    return (num(a), num(b)), j


class Picture:
    def __init__(self):
        self.curves = []      # (points, closed, kind)
        self.dots = []        # (point, diameter, marker)
        self.arrows = []      # (start, end)


def interpret(body, boxes, pic=None, origin=(Fr(0), Fr(0)), state=None, qN=24, cN=48):
    if pic is None:
        pic = Picture()
    if state is None:
        state = {'marker': None}
    s = body; i = 0
    ox, oy = origin
    while i < len(s):
        if s[i] != '\\':
            i += 1; continue
        m = re.match(r'\\([A-Za-z]+\*?)', s[i:])
        if not m:
            i += 2; continue
        cmd = m.group(1); i += len(m.group(0))
        if cmd == 'FPCMARK':
            c, i = read_group(s, skip_ws(s, i)); state['marker'] = c
        elif cmd == 'put':
            (x, y), i = read_pair(s, i)
            i = skip_ws(s, i)
            c, i = read_group(s, i)
            interpret(c, boxes, pic, (ox + x, oy + y), state, qN, cN)
        elif cmd == 'multiput':
            (x, y), i = read_pair(s, i)
            (dx, dy), i = read_pair(s, i)
            i = skip_ws(s, i); nn, i = read_group(s, i)
            i = skip_ws(s, i); c, i = read_group(s, i)
            for k in range(int(nn)):
                interpret(c, boxes, pic, (ox + x + k * dx, oy + y + k * dy), state, qN, cN)
        elif cmd == 'qbezier':
            i = skip_ws(s, i)
            if s[i] == '[':
                _, i = read_group(s, i, '[', ']')
            p0, i = read_pair(s, i); p1, i = read_pair(s, i); p2, i = read_pair(s, i)
            sh = lambda p: (ox + p[0], oy + p[1])
            pic.curves.append((qbezier(sh(p0), sh(p1), sh(p2), qN), False, 'qbezier'))
        elif cmd in ('line', 'vector'):
            (dx, dy), i = read_pair(s, i)
            i = skip_ws(s, i); L, i = read_group(s, i); L = num(L)
            if dx == 0:
                ex, ey = Fr(0), (L if dy > 0 else -L)
            else:
                ex = L if dx > 0 else -L
                ey = ex * dy / dx
            seg = ((ox, oy), (ox + ex, oy + ey))
            if cmd == 'line':
                pic.curves.append(([seg[0], seg[1]], False, 'line'))
            else:
                pic.arrows.append(seg)
        elif cmd in ('circle', 'circle*'):
            i = skip_ws(s, i); d, i = read_group(s, i); d = num(d)
            if cmd == 'circle*':
                pic.dots.append(((ox, oy), d, state['marker']))
            else:
                pic.curves.append((circle((ox, oy), d / 2, cN), True, 'circle'))
        elif cmd == 'makebox':
            i = skip_ws(s, i)
            dims = None
            if i < len(s) and s[i] == '(':
                dims, i = read_pair(s, i)
            i = skip_ws(s, i)
            pos = ''
            if i < len(s) and s[i] == '[':
                pos, i = read_group(s, i, '[', ']')
            i = skip_ws(s, i)
            c, i = read_group(s, i)
            # find a usebox inside: centre it according to pos
            if '\\circledplus' in c or '\\circleddash' in c:
                pic.dots.append(((ox, oy), Fr(0), '+' if '\\circledplus' in c else '-'))
                continue
            mu = re.search(r'\\usebox\{\\([A-Za-z]+)\}', c)
            if mu and mu.group(1) in boxes:
                w, h, bc = boxes[mu.group(1)]
                sx = Fr(0) if 'l' in pos else (-w if 'r' in pos else -w / 2)
                sy = Fr(0) if 'b' in pos else (-h if 't' in pos else -h / 2)
                if dims is not None and dims != (0, 0):
                    sx, sy = Fr(0), Fr(0)
                interpret(bc, boxes, pic, (ox + sx, oy + sy), state, qN, cN)
            else:
                interpret(c, boxes, pic, (ox, oy), state, qN, cN)
        elif cmd == 'usebox':
            i = skip_ws(s, i); c, i = read_group(s, i)
            name = c.strip().lstrip('\\')
            if name in boxes:
                w, h, bc = boxes[name]
                interpret(bc, boxes, pic, (ox, oy), state, qN, cN)
        elif cmd in ('red', 'blue', 'green', 'textcolor'):
            i = skip_ws(s, i)
            if cmd == 'textcolor':
                _, i = read_group(s, i); i = skip_ws(s, i)
            c, i = read_group(s, i)
            interpret(c, boxes, pic, (ox, oy), state, qN, cN)
        elif cmd == 'oval':
            raise NotImplementedError('oval')
        else:
            pass
    return pic


def load_boxes(src):
    boxes = {}
    for m in re.finditer(r'\\savebox\{\\([A-Za-z]+)\}\(([^)]*)\)(\[[a-z]*\])?\{', src):
        name = m.group(1)
        w, h = [num(x) for x in m.group(2).split(',')]
        c, _ = read_group(src, m.end() - 1)
        boxes[name] = (w, h, c)
    return boxes


_SRC_CACHE = {}


def source():
    if 'src' not in _SRC_CACHE:
        raw = open(SRC).read()
        # drop \iffalse ... \fi blocks
        raw = re.sub(r'\\iffalse.*?\\fi\b', '', raw, flags=re.S)
        _SRC_CACHE['src'] = strip_comments(raw)
        _SRC_CACHE['boxes'] = load_boxes(_SRC_CACHE['src'])
    return _SRC_CACHE['src'], _SRC_CACHE['boxes']


def figure_pictures(label, qN=24, cN=48):
    """All picture environments of the figure with the given label, interpreted."""
    src, boxes = source()
    k = src.index('\\label{%s}' % label)
    st = src.rindex('\\begin{figure}', 0, k)
    en = src.index('\\end{figure}', k)
    blk = src[st:en]
    pics = []
    for m in re.finditer(r'\\begin\{picture\}', blk):
        j = m.end()
        e = blk.index('\\end{picture}', j)
        pics.append(interpret(blk[j:e], boxes, qN=qN, cN=cN))
    return pics


def divide_of(pic, kinds=('qbezier', 'line', 'circle'), drop=None, name=''):
    curves = [(pts, closed) for (pts, closed, kind) in pic.curves
              if kind in kinds and (drop is None or not drop(pts, closed, kind))]
    return Divide(curves, name=name)


def drawn_quiver(pic, tol=Fr(6)):
    """Quiver drawn by arrows between dots: returns (dots, B) with B over the dot indices."""
    dots = [d[0] for d in pic.dots]
    n = len(dots)
    B = [[0] * n for _ in range(n)]
    def nearest(p):
        best = min(range(n), key=lambda k: (dots[k][0] - p[0]) ** 2 + (dots[k][1] - p[1]) ** 2)
        dist2 = (dots[best][0] - p[0]) ** 2 + (dots[best][1] - p[1]) ** 2
        return best, dist2
    for (a, b) in pic.arrows:
        i, da = nearest(a); j, db = nearest(b)
        if da > tol * tol or db > tol * tol or i == j:
            raise ValueError('arrow %s -> %s does not join two dots (d^2 = %s, %s)' % (a, b, da, db))
        B[i][j] += 1; B[j][i] -= 1
    return dots, B


def point_in_polygon(p, poly):
    """Exact even-odd test (p not on the boundary)."""
    x, y = p; inside = False
    m = len(poly)
    for k in range(m):
        (x1, y1), (x2, y2) = poly[k], poly[(k + 1) % m]
        if (y1 > y) != (y2 > y):
            xi = x1 + (y - y1) * (x2 - x1) / (y2 - y1)
            if xi > x:
                inside = not inside
    return inside


def match_dots(D, dots, tol=Fr(4)):
    """Identify drawn dots with vertices of Q(D): a dot within tol of a node is that node, otherwise the region
    (bounded face) containing it.  Returns list idx (dot -> quiver vertex index) or raises."""
    pos = {}
    for k, (c, v) in enumerate(D.order):
        pos[(c, v)] = k
    out = []
    for p in dots:
        best = None
        for v in D.nodes:
            q = D.pts[v]
            if (q[0] - p[0]) ** 2 + (q[1] - p[1]) ** 2 <= tol * tol:
                best = ('o', v)
        if best is None:
            for f in D.regions:
                poly = [D.pts[u] for (u, w) in D.face_walk[f]]
                if point_in_polygon(p, poly):
                    best = ('+' if D.sign[f] == 0 else '-', f)
        if best is None:
            raise ValueError('dot %s matches no node/region' % (p,))
        out.append(pos[best])
    return out


def drawn_ag(pic, kinds=('line', 'qbezier'), tol=Fr(6)):
    """AG diagram drawn with edges (lines/qbeziers) between vertex marks: returns (dots, colours, A) with A the
    symmetric edge-multiplicity matrix; colours 'o' (filled dot), '+', '-'."""
    dots = [d[0] for d in pic.dots]
    cols = ['o' if d[2] not in ('+', '-') else d[2] for d in pic.dots]
    n = len(dots)
    A = [[0] * n for _ in range(n)]
    def nearest(p):
        best = min(range(n), key=lambda k: (dots[k][0] - p[0]) ** 2 + (dots[k][1] - p[1]) ** 2)
        return best, (dots[best][0] - p[0]) ** 2 + (dots[best][1] - p[1]) ** 2
    for pts, closed, kind in pic.curves:
        if kind not in kinds:
            continue
        i, da = nearest(pts[0]); j, db = nearest(pts[-1])
        if da > tol * tol or db > tol * tol or i == j:
            continue
        A[i][j] += 1; A[j][i] += 1
    return dots, cols, A
