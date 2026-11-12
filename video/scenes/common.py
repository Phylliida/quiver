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
VCOL = ['#6fa8ff', '#7ee0a1', '#c792ea', '#ffcb6b']   # vertex 1..4
FONT = 'DejaVu Sans'

config.background_color = BG


def T(s, size=30, color=INK, **kw):
    return Text(s, font=FONT, font_size=size, color=color, **kw)


def M(s, size=36, color=INK, **kw):
    return MathTex(s, font_size=size, color=color, **kw)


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
            Narrated.beats = json.load(open(os.path.join(AUDIO, 'beats.json')))

    def now(self):
        return self.renderer.time

    def say(self, bid):
        b = self.beats[bid]
        self.add_sound(os.path.join(AUDIO, bid + '.wav'))
        return self.now() + b['duration']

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
