"""Shared style, narration timing and hyperbolic-disk helpers for the quiver video."""
import json, math, cmath, os
import numpy as np
from manim import *

ROOT = '/home/bepis/math/quiver-mutation/video'
DATA = os.path.join(ROOT, 'data')
AUDIO = os.path.join(ROOT, 'audio')

# ---------------------------------------------------------------- palette (fixed meaning per color)
BG = '#0e1422'
INK = '#e8e6df'          # main text
MUTED = '#8a93a6'
WALL = '#7d8fb3'
GOLD = '#f2b134'         # acyclic / axis / rho
POS = '#3cc6b5'          # positive c-vectors (teal)
NEG = '#f26b5b'          # negative c-vectors (coral)
PCOL = '#f39c4a'         # p (orange)
QCOL = '#5b9cf2'         # q (blue)
VCOL = ['#6fa8ff', '#7ee0a1', '#c792ea', '#ffcb6b', '#ff9eb0']   # vertex 1..5
FONT = 'DejaVu Sans'

config.background_color = BG


def T(s, size=30, color=INK, **kw):
    return Text(s, font=FONT, font_size=size, color=color, **kw)


def M(s, size=36, color=INK, **kw):
    return MathTex(s, font_size=size * 1.2, color=color, **kw)


PANEL_X = 1.45      # left edge of the right-hand text panel
PANEL_W = 5.4       # its maximum width


def panel(mob, y=None, below=None, buff=0.35):
    """left-align mob in the right panel, at height y or below another mobject; shrink if too wide."""
    if mob.width > PANEL_W:
        mob.scale_to_fit_width(PANEL_W)
    if below is not None:
        mob.next_to(below, DOWN, buff=buff)
    elif y is not None:
        mob.move_to([0, y, 0])
    mob.shift((PANEL_X - mob.get_left()[0]) * RIGHT)
    return mob


def badge(text, color, size=24):
    t = T(text, size, color)
    box = SurroundingRectangle(t, buff=0.18, corner_radius=0.15, color=color, stroke_width=2)
    return VGroup(box, t)


class Narrated(Scene):
    """Scene with narration beats: say(id) starts the audio and returns its end time."""
    beats = None

    def setup(self):
        if Narrated.beats is None:
            import re, wave
            beats = {}
            for line in open(os.path.join(ROOT, 'script.md')):
                m = re.match(r'^N\[([a-z0-9]+)\]: (.*)$', line.strip())
                if not m:
                    continue
                pm = re.search(r'\[PAUSE (\d+(?:\.\d+)?)\]', m.group(2))
                wav = os.path.join(AUDIO, m.group(1) + '.wav')
                dur = 0.0
                if os.path.exists(wav):
                    with wave.open(wav) as w:
                        dur = w.getnframes() / w.getframerate()
                text = re.sub(r'\s*\[PAUSE [^\]]*\]', '', m.group(2)).strip()
                beats[m.group(1)] = dict(duration=dur, pause=float(pm.group(1)) if pm else 0.0, text=text)
            Narrated.beats = beats

    def now(self):
        return self.renderer.time

    def say(self, bid):
        b = self.beats[bid]
        self.add_sound(os.path.join(AUDIO, bid + '.wav'))
        if not hasattr(self, '_beatlog'):
            self._beatlog = []
        self._beatlog.append((bid, self.now()))
        if not hasattr(self, '_start'):
            self._start = {}
        self._start[bid] = self.now()
        return self.now() + b['duration']

    def cue(self, bid, phrase):
        """estimated time at which `phrase` is spoken in beat bid (speech rate taken as uniform per character)."""
        b = self.beats[bid]; i = b['text'].find(phrase)
        assert i >= 0, (bid, phrase)
        return self._start[bid] + b['duration'] * i / len(b['text'])

    def at(self, bid, phrase):
        self.until(self.cue(bid, phrase))

    def tear_down(self):
        os.makedirs(os.path.join(ROOT, 'timing'), exist_ok=True)
        json.dump(getattr(self, '_beatlog', []), open(os.path.join(ROOT, 'timing', type(self).__name__ + '.json'), 'w'))

    def until(self, t, extra=0.0):
        dt = t + extra - self.now()
        if dt > 1 / 30:
            self.wait(dt)

    def pause_card(self, seconds, where=None):
        card = VGroup(RoundedRectangle(width=4.2, height=0.9, corner_radius=0.2, stroke_color=GOLD,
                                       fill_color=BG, fill_opacity=0.9),
                      T('Pause and think', 30, GOLD))
        card[1].move_to(card[0])
        if where is None:
            card.to_corner(UR, buff=0.4)
        else:
            card.move_to(where)
        self.play(FadeIn(card, shift=0.2 * DOWN), run_time=0.4)
        self.wait(max(seconds - 0.8, 0.1))
        self.play(FadeOut(card), run_time=0.4)


# ---------------------------------------------------------------- Poincare disk geometry (complex numbers)

def geodesic_points(a, b, n=40):
    """points of the hyperbolic geodesic between boundary points a, b (unit complex numbers)."""
    if abs(a + b) < 1e-6 or abs((a * b.conjugate()).imag) < 1e-9:
        return [a + (b - a) * t for t in np.linspace(0, 1, n)]
    c = (a + b) / (1 + (a * b.conjugate()).real)
    r = math.sqrt(max(abs(c) ** 2 - 1, 0))
    t0, t1 = cmath.phase(a - c), cmath.phase(b - c)
    dt = (t1 - t0 + math.pi) % (2 * math.pi) - math.pi
    return [c + r * cmath.exp(1j * (t0 + dt * s)) for s in np.linspace(0, 1, n)]


def interior_geodesic(z, w, n=40):
    """geodesic segment between interior points z, w of the disk."""
    # move z to 0, then the segment is a straight radius
    m = lambda x: (x - z) / (1 - z.conjugate() * x)
    mi = lambda x: (x + z) / (1 + z.conjugate() * x)
    W = m(w)
    return [mi(W * t) for t in np.linspace(0, 1, n)]


def mobius_translate(k):
    """hyperbolic translation along the real diameter towards +1 (k = tanh(d/2))."""
    return lambda z: (z + k) / (1 + k * z)


class Disk:
    """maps the unit disk to the screen: centre, radius."""
    def __init__(self, center=ORIGIN, radius=3.3):
        self.c = np.array(center, dtype=float); self.r = radius

    def pt(self, z):
        return self.c + self.r * np.array([z.real, z.imag, 0.0])

    def path(self, zs, **kw):
        m = VMobject(**kw)
        m.set_points_as_corners([self.pt(z) for z in zs])
        return m

    def geodesic(self, a, b, **kw):
        return self.path(geodesic_points(a, b), **kw)

    def ideal_triangle(self, vs, **kw):
        a, b, c = vs
        pts = geodesic_points(a, b)[:-1] + geodesic_points(b, c)[:-1] + geodesic_points(c, a)[:-1]
        poly = VMobject(**kw)
        poly.set_points_as_corners([self.pt(z) for z in pts] + [self.pt(pts[0])])
        return poly


def load_hyper():
    d = json.load(open(os.path.join(DATA, 'hyper3.json')))
    nm = json.load(open(os.path.join(DATA, 'disk_norm.json')))
    a = complex(*nm['a']); rot = complex(*nm['rot'])
    F = lambda z: rot * (z - a) / (1 - a.conjugate() * z)

    def bnd(x, y):
        z = complex(x, y); return z / abs(z)
    walls = []
    for w in d['walls']:
        e0, e1 = (F(bnd(*e)) for e in w['ends'])
        walls.append(dict(root=w['root'], ends=(e0, e1)))
    chambers = []
    for c in d['chambers']:
        vs = [F(bnd(*v)) for v in c['verts']]
        chambers.append(dict(simple=c['simple'], verts=vs, acyclic=c['acyclic'], depth=c['depth']))
    return d, walls, chambers


def arc_size(e0, e1):
    """angle subtended by the geodesic's endpoints (0 .. pi)."""
    return abs(cmath.phase(e0 * e1.conjugate()))


# ---------------------------------------------------------------- Q0 = (2,2,2) world: roots -> disk
S0 = np.array([[2, -2, -2], [-2, 2, -2], [-2, -2, 2]], dtype=float)
_f0 = np.ones(3) / math.sqrt(6); _f1 = np.array([1, -1, 0]) / math.sqrt(8); _f2 = np.array([1, 1, -2]) / math.sqrt(24)
_nm = json.load(open(os.path.join(DATA, 'disk_norm.json')))
_A = complex(*_nm['a']); _ROT = complex(*_nm['rot'])


def normalize(z):
    return _ROT * (z - _A) / (1 - _A.conjugate() * z)


def _sf(x, y):
    return np.asarray(x, float) @ S0 @ np.asarray(y, float)


def root_ends(beta):
    """ideal endpoints (normalized Poincare disk) of the wall of the root beta (Q0 coordinates)."""
    a, b, c = _sf(_f1, beta), _sf(_f2, beta), _sf(_f0, beta)
    r2 = a * a + b * b; px, py = -c * a / r2, -c * b / r2; d2 = px * px + py * py
    t = math.sqrt(max(1 - d2, 0) / r2)
    e0 = complex(px - b * t, py + a * t); e1 = complex(px + b * t, py - a * t)
    return normalize(e0 / abs(e0)), normalize(e1 / abs(e1))


def vec_point(x):
    """normalized Poincare point of a timelike vector x (functional S0(x, -))."""
    T_ = -_sf(x, _f0); X = _sf(x, _f1) / T_; Y = _sf(x, _f2) / T_
    r2 = X * X + Y * Y; s = 1 + math.sqrt(max(1 - r2, 0))
    return normalize(complex(X / s, Y / s))


def tessellation(disk, walls, chambers, wall_op=1.0, min_size=0.025, gold_op=0.62):
    vis = [w for w in walls if arc_size(*w['ends']) > min_size]
    vis.sort(key=lambda w: -arc_size(*w['ends']))
    wg = VGroup()
    for w in vis:
        s = arc_size(*w['ends'])
        wg.add(disk.geodesic(*w['ends'], stroke_color=WALL, stroke_width=0.5 + 2.4 * s / math.pi,
                             stroke_opacity=wall_op * min(1.0, 0.35 + s)))
    gold = sorted([c for c in chambers if c['acyclic']], key=lambda c: sum(v.real for v in c['verts']))
    gg = VGroup(*[disk.ideal_triangle(c['verts'], stroke_color=BG, stroke_width=3, fill_color=GOLD,
                                      fill_opacity=gold_op) for c in gold])
    return wg, gg, gold


# ---------------------------------------------------------------- quivers

def quiver_mob(B, pos, vcolors=None, r=0.3, wsize=26, sw=3.5, label_t=None, frozen=(), labels=None):
    """VGroup(verts, edges, weights) for a skew-symmetric B at screen positions pos. edges/weights are dicts."""
    n = len(B); vcolors = vcolors or VCOL
    verts = VGroup()
    for i in range(n):
        col = MUTED if i in frozen else vcolors[i % len(vcolors)]
        if i in frozen:
            c = Square(side_length=2 * r, color=col, stroke_width=3, fill_color=BG, fill_opacity=1)
        else:
            c = Circle(radius=r, color=col, stroke_width=3, fill_color=BG, fill_opacity=1)
        txt = labels[i] if labels else str(i + 1)
        c.move_to(pos[i]); lab = T(txt, int(wsize * 0.95), col).move_to(pos[i])
        verts.add(VGroup(c, lab))
    edges, weights = {}, {}
    for i in range(n):
        for j in range(i + 1, n):
            b = B[i][j]
            if b == 0:
                continue
            s, e = (i, j) if b > 0 else (j, i)
            P, Q = np.array(pos[s], float), np.array(pos[e], float)
            arr = Arrow(P, Q, buff=r + 0.06, stroke_width=sw, tip_length=0.22, color=INK,
                        max_tip_length_to_length_ratio=0.12, max_stroke_width_to_length_ratio=20)
            edges[(i, j)] = arr
            t = 0.5 if label_t is None else label_t.get((i, j), 0.5)
            A_, B_ = np.array(pos[i], float), np.array(pos[j], float)
            mid = A_ + t * (B_ - A_); d = B_ - A_; nrm = np.array([-d[1], d[0], 0]) / (np.linalg.norm(d) + 1e-9)
            lab = T(str(abs(b)), wsize, INK)
            lab.move_to(mid + 0.26 * nrm)
            weights[(i, j)] = lab
    g = VGroup(VGroup(*edges.values()), VGroup(*weights.values()), verts)
    g.edges, g.weights, g.verts, g.B = edges, weights, verts, [list(r_) for r_ in B]
    return g


def mutate(B, k):
    n = len(B); C = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == k or j == k:
                C[i][j] = -B[i][j]
            else:
                C[i][j] = B[i][j] + max(B[i][k], 0) * max(B[k][j], 0) - max(-B[i][k], 0) * max(-B[k][j], 0)
    return C


def from_upper(u, n):
    B = [[0] * n for _ in range(n)]; it = iter(u)
    for i in range(n):
        for j in range(i + 1, n):
            v = next(it); B[i][j] = v; B[j][i] = -v
    return B


def quiver_transition(old, new, k=None):
    """animations morphing quiver_mob old into new (same positions)."""
    anims = []
    keys = set(old.edges) | set(new.edges)
    for key in keys:
        if key in old.edges and key in new.edges:
            same_dir = (old.B[key[0]][key[1]] > 0) == (new.B[key[0]][key[1]] > 0)
            if same_dir:
                anims.append(Transform(old.edges[key], new.edges[key]))
            else:
                anims += [FadeOut(old.edges[key]), FadeIn(new.edges[key])]
            anims += [FadeOut(old.weights[key]), FadeIn(new.weights[key])]
        elif key in old.edges:
            anims += [FadeOut(old.edges[key]), FadeOut(old.weights[key])]
        else:
            anims += [GrowArrow(new.edges[key]), FadeIn(new.weights[key])]
    if k is not None:
        anims.append(Flash(old.verts[k].get_center(), color=GOLD, flash_radius=0.45, line_length=0.18))
    return anims


def caption_box(lines, color=INK, size=28):
    g = VGroup(*[T(s, size, color) for s in lines]).arrange(DOWN, aligned_edge=LEFT, buff=0.15)
    return g
