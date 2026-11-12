"""Chapter 4: why it never misses (completeness)."""
from common import *

RHO = 9 + 4 * math.sqrt(5)
YP = [0.9256147934109581, 0.3535533905932738, 0.13504537836886324]
YM = [0.15278640450004205, 0.4, 1.047213595499958]


def strip_nodes(m_range=range(-2, 4)):
    """(m, i, x) for tau^{-m} P_i, x = -log u (shifted so P2 at 0)."""
    out = []
    for m in m_range:
        for i in range(3):
            u = RHO ** (-2 * m) * RHO ** -2 * YM[i] / YP[i]
            out.append((m, i, -math.log(u)))
    x0 = [x for (m, i, x) in out if m == 0 and i == 1][0]
    return sorted([(m, i, x - x0) for (m, i, x) in out], key=lambda t: t[2])


class Miss(Narrated):
    def construct(self):
        end = self.say('miss1')
        sup = T('Suppose B really is mutation-acyclic.', 32).to_edge(UP, buff=0.6)
        self.play(FadeIn(sup), run_time=0.8)
        self.wait(2.0)
        so = VGroup(T('seed order σ*:', 28, GOLD), T('the Speyer–Thomas order of its c-vectors', 26)).arrange(RIGHT, buff=0.25)
        so.next_to(sup, DOWN, buff=0.5)
        self.play(FadeIn(so), run_time=0.8)
        self.wait(2.5)
        l = VGroup(M(r'U(B,\sigma^*)', 40), T('companion world', 22, MUTED)).arrange(DOWN, buff=0.12).move_to(LEFT * 3.8 + DOWN * 0.6)
        r = VGroup(M(r'\chi_{Q_0}', 44, GOLD), T("Q₀'s world", 22, MUTED)).arrange(DOWN, buff=0.12).move_to(RIGHT * 3.8 + DOWN * 0.6)
        arr = DoubleArrow(l.get_right(), r.get_left(), buff=0.3, color=GOLD, stroke_width=4)
        al = T('same form, different basis', 24, GOLD).next_to(arr, UP, buff=0.12)
        self.play(FadeIn(l), FadeIn(r), GrowFromCenter(arr), FadeIn(al), run_time=1.2)
        items = VGroup(*[T(s, 24, MUTED) for s in ('lattice', 'reflections', 'Coxeter element', 'axis')]).arrange(RIGHT, buff=0.6)
        items.next_to(arr, DOWN, buff=0.9)
        self.play(LaggedStart(*[FadeIn(i) for i in items], lag_ratio=0.3), run_time=1.6)
        self.until(end)

        end = self.say('miss2')
        self.play(FadeOut(VGroup(l, r, arr, al, items)), run_time=0.5)
        checks = VGroup(*[VGroup(Square(0.4, color=INK, stroke_width=2), T(s, 30)).arrange(RIGHT, buff=0.35)
                          for s in ('the descent does not get stuck', 'the descent stops',
                                    'it stops in a golden (acyclic) chamber')]).arrange(DOWN, aligned_edge=LEFT, buff=0.45)
        checks.move_to(DOWN * 0.9)
        for c in checks:
            self.play(FadeIn(c, shift=0.2 * RIGHT), run_time=0.6)
            self.wait(1.2)
        heart = T('← the heart of the matter', 26, GOLD).next_to(checks[2], RIGHT, buff=0.3)
        self.play(FadeIn(heart), checks[2][1].animate.set_color(GOLD), run_time=0.8)
        self.until(end, extra=0.3)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)


class Strip(Narrated):
    """the transjective component as a strip; (p, q); cutoffs and slices."""
    def construct(self):
        nodes = strip_nodes()
        SC = 0.78; Y0 = 1.3; ROWY = {2: 0.8, 1: 0.0, 0: -0.8}
        pos = {}
        for (m, i, x) in nodes:
            if -5.6 < x * SC < 6.6:
                pos[(m, i)] = np.array([x * SC, Y0 + ROWY[i], 0])
        order = [k for k in sorted(pos, key=lambda k: pos[k][0])]
        dots = {k: Dot(pos[k], radius=0.1, color=VCOL[k[1]]) for k in order}
        arrows = []
        for a in range(len(order)):
            for b in (a + 1, a + 2):
                if b < len(order):
                    arrows.append((order[a], order[b], Arrow(pos[order[a]], pos[order[b]], buff=0.14, stroke_width=2.5,
                                                             tip_length=0.15, color=WALL)))
        end = self.say('strip1')
        ttl = T('the transjective component', 30, INK).to_edge(UP, buff=0.35)
        self.play(FadeIn(ttl), run_time=0.6)
        self.play(LaggedStart(*[GrowFromCenter(d) for d in dots.values()], lag_ratio=0.04), run_time=1.6)
        rows = VGroup(*[T('vertex %d' % (i + 1), 20, VCOL[i]).move_to([-6.45, Y0 + ROWY[i], 0]) for i in range(3)])
        self.play(FadeIn(rows), run_time=0.5)
        labs = VGroup()
        for i in range(3):
            labs.add(M(r'P_%d' % (i + 1), 26, VCOL[i]).next_to(dots[(0, i)], DOWN, buff=0.12))
            if (1, i) in dots:
                labs.add(M(r'\tau^{-1}P_%d' % (i + 1), 24, VCOL[i]).next_to(dots[(1, i)], DOWN, buff=0.12))
        self.play(FadeIn(labs), run_time=0.8)
        self.wait(2.0)
        tau = CurvedArrow(pos[(1, 1)] + UP * 0.35, pos[(0, 1)] + UP * 0.35, angle=0.9, color=GOLD, stroke_width=3)
        taul = M(r'\tau \;(\text{apply } c)', 30, GOLD).next_to(tau, UP, buff=0.05)
        self.play(Create(tau), FadeIn(taul), run_time=1.2)
        self.wait(2.0)
        self.play(LaggedStart(*[GrowArrow(a[2]) for a in arrows], lag_ratio=0.03), run_time=2.2)
        mp = T('arrow = a nonzero map', 24, MUTED).move_to(DOWN * 0.6)
        self.play(FadeIn(mp), run_time=0.6)
        self.until(end)

        # ---------- (p, q) plane
        end = self.say('pq1')
        self.play(FadeOut(VGroup(mp, tau, taul)), run_time=0.4)
        O = np.array([-3.0, -3.4, 0]); R = 2.4
        ax = VGroup(Arrow(O + LEFT * 0.2, O + RIGHT * 3.2, buff=0, color=PCOL, stroke_width=3, tip_length=0.2),
                    Arrow(O + DOWN * 0.2, O + UP * 2.9, buff=0, color=QCOL, stroke_width=3, tip_length=0.2))
        axl = VGroup(M('p', 34, PCOL).next_to(ax[0], RIGHT, buff=0.1), M('q', 34, QCOL).next_to(ax[1], UP, buff=0.05))
        self.play(Create(ax), FadeIn(axl), run_time=1.0)
        fq = T('both > 0 on the strip', 22, MUTED).next_to(O, RIGHT, buff=0.3).shift(DOWN * 0.35)
        self.play(FadeIn(fq), run_time=0.5)
        sel = [(0, 2), (0, 1), (0, 0), (1, 2), (1, 1)]
        if (-1, 0) in pos:
            sel = [(-1, 0)] + sel

        def angle(k):
            idx = pos[k][0] / SC / 1.925          # node index along the strip (P2 = 0)
            return math.radians(45 + 11 * idx)
        pts = {}
        for k in sel:
            th = angle(k); pts[k] = O + R * np.array([math.cos(th), math.sin(th), 0])
        pdots = VGroup(*[Dot(pts[k], radius=0.09, color=VCOL[k[1]]) for k in sel])
        links = VGroup(*[DashedLine(pos[k], pts[k], color=VCOL[k[1]], stroke_width=1.2, stroke_opacity=0.5) for k in sel])
        self.play(Create(links), FadeIn(pdots), run_time=1.6)
        rule = VGroup(M(r'p(\tau X) = \rho\, p(X)', 34, PCOL), M(r'q(\tau X) = q(X)/\rho', 34, QCOL),
                      M(r'u = p/q:\quad u(\tau X) = \rho^2\, u(X)', 34, GOLD)).arrange(DOWN, aligned_edge=LEFT, buff=0.22)
        rule.move_to([3.3, -2.3, 0])
        self.play(FadeIn(rule[0]), FadeIn(rule[1]), run_time=1.0)
        self.wait(2.5)
        self.play(FadeIn(rule[2]), run_time=0.8)
        self.until(end)

        end = self.say('pq2')
        self.play(FadeOut(links), run_time=0.4)
        rays = VGroup(*[DashedLine(O, O + 2.9 * (pts[k] - O) / np.linalg.norm(pts[k] - O), color=VCOL[k[1]],
                                   stroke_width=1.5) for k in sel])
        self.play(Create(rays), run_time=1.2)
        sch = T('(schematic)', 20, MUTED).next_to(ax[1], RIGHT, buff=0.15).shift(DOWN * 2.4)
        lean = VGroup(T('big u: leans toward p', 22, PCOL), T('small u: leans toward q', 22, QCOL)).arrange(DOWN, aligned_edge=LEFT, buff=0.1)
        lean.next_to(O, RIGHT, buff=3.4).shift(UP * 2.2)
        self.play(FadeIn(lean), FadeIn(sch), run_time=0.8)
        self.until(end, extra=0.2)
        self.play(FadeOut(VGroup(ax, axl, fq, pdots, rays, rule, lean, sch)), run_time=0.6)

        # ---------- cutoffs
        end = self.say('cut1')
        xc = ValueTracker(-3.0)
        cut = always_redraw(lambda: DashedLine([xc.get_value(), Y0 + 1.35, 0], [xc.get_value(), Y0 - 1.35, 0],
                                               color=GOLD, stroke_width=4))
        for k, dd in dots.items():
            dd.add_updater(lambda m, k=k: m.set_color(GOLD if pos[k][0] > xc.get_value() else VCOL[k[1]]).set_opacity(
                1.0 if pos[k][0] > xc.get_value() else 0.45))
        self.play(FadeOut(labs), Create(cut), run_time=0.8)
        ex = VGroup(M(r'\varphi_u > 0 \ \text{ exactly on }\ \{X : u(X) < u\}', 36), T('+ all roots off the strip', 24, MUTED)).arrange(
            DOWN, buff=0.15).move_to(DOWN * 1.4)
        self.play(FadeIn(ex), run_time=0.8)
        self.wait(3.0)
        sl = T('walking along the axis  =  sliding the cutoff', 28, GOLD).move_to(DOWN * 2.8)
        self.play(FadeIn(sl), run_time=0.6)
        self.play(xc.animate.set_value(2.2), run_time=4.0, rate_func=there_and_back)
        self.play(xc.animate.set_value(-0.9), run_time=1.0)
        self.until(end)

        end = self.say('cut2')
        self.play(FadeOut(VGroup(ex, sl)), run_time=0.4)
        cross = [a for a in arrows if pos[a[0]][0] < -0.9 < pos[a[1]][0]]
        self.play(*[a[2].animate.set_color(POS).set_stroke(width=4) for a in cross], run_time=0.8)
        ok = T('every arrow across the cutoff points INTO the lit side', 26, POS).move_to(DOWN * 1.2)
        self.play(FadeIn(ok), run_time=0.6)
        bad_from = [k for k in order if pos[k][0] > -0.9][1]
        bad_to = [k for k in order if pos[k][0] < -0.9][-1]
        bad = Arrow(pos[bad_from] + DOWN * 0.05, pos[bad_to] + DOWN * 0.05, buff=0.14, color=NEG, stroke_width=4)
        badx = T('✗', 34, NEG).next_to(bad, DOWN, buff=0.05)
        self.play(GrowArrow(bad), FadeIn(badx), run_time=0.8)
        nb = T('an arrow leaving the lit side would break it', 24, NEG).next_to(ok, DOWN, buff=0.2)
        self.play(FadeIn(nb), run_time=0.6)
        self.wait(1.5)
        self.play(FadeOut(VGroup(bad, badx, nb)), run_time=0.4)
        first = []
        for i in range(3):
            lit = [k for k in order if k[1] == i and pos[k][0] > -0.9]
            first.append(lit[0])
        ring = VGroup(*[Circle(radius=0.2, color=INK, stroke_width=3).move_to(pos[k]) for k in first])
        sl_arrows = [a[2] for a in arrows if a[0] in first and a[1] in first]
        self.play(Create(ring), *[a.animate.set_color(GOLD).set_stroke(width=5) for a in sl_arrows], run_time=0.8)
        slc = VGroup(T('slice = closed under arrows', 28, GOLD),
                     T('a copy of an acyclic quiver, obtained from Q₀', 24),
                     T('by reflecting at sinks and sources', 24)).arrange(DOWN, buff=0.12).move_to(DOWN * 2.7)
        self.play(FadeIn(slc), run_time=1.0)
        self.until(end, extra=0.3)
        for d in dots.values():
            d.clear_updaters()
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)


class TheoremM(Narrated):
    def construct(self):
        end = self.say('thm1')
        box = RoundedRectangle(width=11.5, height=2.6, corner_radius=0.25, stroke_color=GOLD, stroke_width=3)
        title = T('Theorem M', 36, GOLD)
        body = VGroup(M(r'X \not\cong Y \text{ in the strip},\quad \mathrm{Hom}(X, Y) \neq 0', 40),
                      M(r'\Longrightarrow\quad u(X) \;>\; u(Y)', 46, GOLD)).arrange(DOWN, buff=0.3)
        g = VGroup(title, body).arrange(DOWN, buff=0.35).move_to(box)
        VGroup(box, g).move_to(UP * 1.3)
        self.play(Create(box), FadeIn(title), run_time=0.8)
        self.play(Write(body[0]), run_time=1.6)
        self.play(Write(body[1]), run_time=1.2)
        plain = T('u strictly decreases along every map', 28).next_to(box, DOWN, buff=0.4)
        self.play(FadeIn(plain), run_time=0.6)
        self.until(end)

        end = self.say('thm2')
        d, walls, chambers = load_hyper()
        disk = Disk(center=DOWN * 2.15, radius=1.65)
        wg, gg, gold = tessellation(disk, walls, chambers, wall_op=0.6, min_size=0.05)
        circ = Circle(radius=disk.r, color=INK, stroke_width=2).move_to(disk.c)
        axis = Line(disk.pt(-1), disk.pt(1), color=GOLD, stroke_width=3)
        self.play(FadeOut(plain), FadeIn(circ), FadeIn(wg), run_time=0.8)
        self.play(LaggedStart(*[FadeIn(x) for x in gg], lag_ratio=0.1), Create(axis), run_time=2.0)
        lbls = VGroup(T('only the axis triangles glow', 24, MUTED), T('...and all of them do', 24, GOLD)).arrange(DOWN, aligned_edge=LEFT, buff=0.15)
        lbls.next_to(circ, RIGHT, buff=0.6)
        self.play(FadeIn(lbls), run_time=0.8)
        self.until(end, extra=0.3)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)


class ProofM(Narrated):
    def construct(self):
        O = np.array([-5.0, -1.3, 0]); S = 0.92
        TX = -0.4      # left edge of the text column
        def col(m_, y=None, below=None, buff=0.22):
            if m_.width > 5.3:
                m_.scale_to_fit_width(5.3)
            if below is not None:
                m_.next_to(below, DOWN, buff=buff)
            elif y is not None:
                m_.move_to([0, y, 0])
            m_.shift((TX - m_.get_left()[0]) * RIGHT)
            return m_
        P = lambda x, y: O + S * np.array([x, y, 0])
        shade = Polygon(P(0, 0), P(4.4, 0), P(4.4, -2.4), P(0, -2.4), stroke_width=0, fill_color=MUTED, fill_opacity=0.18)
        axes = VGroup(Arrow(P(-1.9, 0), P(4.6, 0), buff=0, color=PCOL, stroke_width=3, tip_length=0.2),
                      Arrow(P(0, -2.5), P(0, 3.4), buff=0, color=QCOL, stroke_width=3, tip_length=0.2))
        axl = VGroup(M('p', 32, PCOL).next_to(axes[0], RIGHT, buff=0.08), M('q', 32, QCOL).next_to(axes[1], UP, buff=0.05))
        quad = VGroup(T('strip', 22, INK).move_to(P(3.6, 3.0)), T('off-strip', 20, MUTED).move_to(P(-1.0, 3.0)),
                      T('shifted', 20, MUTED).move_to(P(-1.0, -1.6)), T('nothing here', 22, MUTED).move_to(P(2.4, -1.9)))
        # meter
        MB = np.array([6.3, -3.3, 0]); MH = 5.8
        frame = Rectangle(width=0.7, height=MH, stroke_color=INK, stroke_width=2).move_to(MB + UP * MH / 2)
        lvl = ValueTracker(0.0)
        fill = always_redraw(lambda: Rectangle(width=0.62, height=max(lvl.get_value(), 0.01), stroke_width=0,
                                               fill_color=NEG if lvl.get_value() > 4.6 else GOLD,
                                               fill_opacity=0.9).move_to(MB + UP * max(lvl.get_value(), 0.01) / 2))
        ml = M(r'v', 34, GOLD).next_to(frame, UP, buff=0.12)
        ceil = DashedLine(MB + UP * 4.6 + LEFT * 0.6, MB + UP * 4.6 + RIGHT * 0.6, color=NEG, stroke_width=4)
        ceill = M(r'\Omega', 34, NEG).next_to(ceil, LEFT, buff=0.12)
        one = Line(MB + UP * 0.6 + LEFT * 0.45, MB + UP * 0.6 + RIGHT * 0.45, color=INK, stroke_width=2)
        onel = M('1', 26).next_to(one, LEFT, buff=0.1)

        A = (1.0, 1.3); Bp = (3.4, 1.6); B = (2.0, 1.9)
        def pt(xy, col, name, side=UP):
            dd = Dot(P(*xy), radius=0.09, color=col)
            return VGroup(dd, M(name, 32, col).next_to(dd, side, buff=0.1))

        end = self.say('pf1')
        self.play(Create(axes), FadeIn(axl), FadeIn(shade), FadeIn(quad), run_time=1.4)
        a = pt(A, POS, 'A', LEFT); b = pt(B, PCOL, 'B', UP)
        self.play(FadeIn(a), FadeIn(b), run_time=0.7)
        mp = Arrow(a[0].get_center(), b[0].get_center(), buff=0.12, color=INK, stroke_width=3)
        self.play(GrowArrow(mp), run_time=0.6)
        viol = col(VGroup(T('violation:', 26, NEG), M(r'A\to B,\ \ u(B)\ge u(A)', 32)).arrange(RIGHT, buff=0.2), y=3.35)
        self.play(FadeIn(viol), run_time=0.7)
        rays = VGroup(DashedLine(P(0, 0), P(A[0] * 2.4, A[1] * 2.4), color=POS, stroke_width=1.5),
                      DashedLine(P(0, 0), P(B[0] * 1.6, B[1] * 1.6), color=PCOL, stroke_width=1.5))
        self.play(Create(rays), run_time=0.8)
        vdef = col(M(r'v = u(B)/u(A) \ \ge 1', 32, GOLD), below=viol)
        self.play(FadeIn(vdef), Create(frame), FadeIn(ml), Create(one), FadeIn(onel), FadeIn(fill), run_time=1.0)
        self.add(fill)
        self.play(lvl.animate.set_value(1.2), run_time=0.8)
        self.until(end)

        end = self.say('pf2')
        self.play(Create(ceil), FadeIn(ceill), run_time=0.8)
        why = col(VGroup(T('maps never point to an earlier', 24, NEG), T('column  ⇒  v ≤ Ω', 24, NEG)).arrange(DOWN, aligned_edge=LEFT, buff=0.08), below=vdef, buff=0.35)
        self.play(FadeIn(why), run_time=0.8)
        self.until(end)

        end = self.say('pf3')
        eng = col(VGroup(T('the engine:', 24, GOLD), badge('violation ⇒ one ≥ ρ² times bigger', GOLD, 24)).arrange(DOWN, aligned_edge=LEFT, buff=0.12), below=why, buff=0.35)
        self.play(FadeIn(eng), run_time=0.8)
        self.wait(1.5)
        self.play(lvl.animate.set_value(2.4), run_time=0.6)
        self.play(lvl.animate.set_value(3.6), run_time=0.6)
        self.play(lvl.animate.set_value(5.2), run_time=0.6)
        boom = T('contradiction', 26, NEG).move_to([4.3, -0.9, 0])
        self.play(FadeIn(boom, scale=1.3), Flash(ceil.get_center(), color=NEG), run_time=0.8)
        self.play(lvl.animate.set_value(1.2), FadeOut(boom), run_time=0.6)
        self.until(end)

        end = self.say('pf4')
        self.play(FadeOut(VGroup(why, eng)), run_time=0.4)
        s1 = col(T('Step 1: slide B left with τ', 26, GOLD), below=vdef, buff=0.35)
        self.play(FadeIn(s1), run_time=0.6)
        bp = pt(Bp, PCOL, "B'", RIGHT)
        path = ArcBetweenPoints(b[0].get_center(), bp[0].get_center(), angle=-0.5, color=PCOL, stroke_width=2)
        self.play(Create(path), FadeIn(bp), FadeOut(mp), run_time=1.2)
        mp2 = Arrow(a[0].get_center(), bp[0].get_center(), buff=0.12, color=INK, stroke_width=3)
        self.play(GrowArrow(mp2), lvl.animate.set_value(2.0), run_time=0.8)
        exc = col(T("exceptional pair: no maps back", 22, MUTED), below=s1, buff=0.12)
        self.play(FadeIn(exc), run_time=0.6)
        self.wait(1.5)
        # Kronecker line v1 - t v0
        kl = DashedLine(P(*Bp), P(Bp[0] - 2.3 * A[0], Bp[1] - 2.3 * A[1]), color=NEG, stroke_width=3)
        kr = col(T('dim Hom ≥ 2 ⇒ a Kronecker family', 22, NEG), below=exc, buff=0.25)
        kr2 = col(T('along this line, forced through the', 22, NEG), below=kr, buff=0.06)
        kr3 = col(T('empty quadrant: impossible', 22, NEG), below=kr2, buff=0.06)
        self.play(Create(kl), FadeIn(kr), FadeIn(kr2), FadeIn(kr3), shade.animate.set_fill(NEG, opacity=0.22), run_time=1.4)
        self.wait(2.0)
        uni = col(T('so dim Hom(A, B′) = 1', 24, GOLD), below=kr3, buff=0.2)
        self.play(FadeIn(uni), FadeOut(kl), shade.animate.set_fill(MUTED, opacity=0.18), run_time=0.8)
        self.until(end)

        end = self.say('pf5')
        self.play(FadeOut(VGroup(s1, exc, kr, kr2, kr3, uni, path, b)), run_time=0.5)
        s2 = col(VGroup(T('Step 2: a triangle', 26, GOLD),
                        VGroup(M(r"A \to B' \to Z", 30), M(r"[Z] = [B'] - [A]", 30)).arrange(RIGHT, buff=0.35)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.12), below=vdef, buff=0.35)
        self.play(FadeIn(s2), run_time=0.8)
        Zv = (Bp[0] - A[0], Bp[1] - A[1])
        ghost = pt((-1.3, 1.2), NEG, 'Z?', LEFT)
        gx = T('✗', 34, NEG).next_to(ghost, DOWN, buff=0.05)
        gtxt = T('here: u(B′) < u(A)', 22, NEG).next_to(gx, DOWN, buff=0.05).align_to(ghost, LEFT)
        self.play(FadeIn(ghost), FadeIn(gx), FadeIn(gtxt), run_time=0.9)
        self.wait(1.5)
        self.play(FadeOut(VGroup(ghost, gx, gtxt)), run_time=0.4)
        z = pt(Zv, VCOL[2], 'Z', DOWN)
        diff = Arrow(a[0].get_center(), bp[0].get_center(), buff=0.12, color=VCOL[2], stroke_width=2)
        para = VGroup(DashedLine(P(0, 0), P(*Zv), color=VCOL[2], stroke_width=2),
                      DashedLine(P(*Zv), P(*Bp), color=MUTED, stroke_width=1.5),
                      DashedLine(P(0, 0), P(*A), color=MUTED, stroke_width=1.5))
        self.play(Create(para), FadeIn(z), run_time=1.2)
        mid = col(VGroup(M(r"[B'] = [A] + [Z]", 30), T('so u(B′) lies between u(A) and u(Z)', 22, MUTED)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.1), below=s2, buff=0.25)
        self.play(FadeIn(mid), run_time=0.8)
        self.play(lvl.animate.set_value(2.6), run_time=0.6)
        self.until(end)

        end = self.say('pf6')
        self.play(FadeOut(mid), run_time=0.4)
        s3 = col(VGroup(T('Step 3: shift by τ', 26, GOLD),
                        VGroup(M(r'\tau^{-1}Z_1 \to Z_3', 30), M(r'v_{\text{new}} \ge \rho^2 v', 32, GOLD)).arrange(RIGHT, buff=0.4)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.12), below=s2, buff=0.35)
        self.play(FadeIn(s3), run_time=0.8)
        self.play(lvl.animate.set_value(3.5), run_time=0.7)
        self.wait(0.4)
        self.play(lvl.animate.set_value(4.3), run_time=0.7)
        self.wait(0.4)
        self.play(lvl.animate.set_value(5.4), run_time=0.7)
        boom = T('through the ceiling!', 26, NEG).move_to([4.0, -0.9, 0])
        self.play(FadeIn(boom, scale=1.3), Flash(ceil.get_center(), color=NEG, flash_radius=0.8), run_time=0.8)
        qed = col(badge('no violations: Theorem M holds', GOLD, 26), y=-2.9)
        self.play(FadeIn(qed), run_time=0.8)
        self.until(end, extra=0.3)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)


class Stuck(Narrated):
    def construct(self):
        end = self.say('stuck1')
        hdr = T('Why the descent cannot get stuck', 32).to_edge(UP, buff=0.4)
        self.play(FadeIn(hdr), run_time=0.6)
        O = np.array([-5.2, -0.6, 0]); k = math.tan(math.radians(32))
        asym = VGroup(Line(O + np.array([-0.5, -0.5 * k, 0]), O + np.array([5.0, 5.0 * k, 0]), color=MUTED, stroke_width=2),
                      Line(O + np.array([-0.5, 0.5 * k, 0]), O + np.array([5.0, -5.0 * k, 0]), color=MUTED, stroke_width=2))
        cone = Polygon(O, O + np.array([5.0, 5.0 * k, 0]), O + np.array([5.0, -5.0 * k, 0]), stroke_width=0,
                       fill_color=POS, fill_opacity=0.1)
        a, b = 1.3, 1.3 * k
        hyp = ParametricFunction(lambda t: O + np.array([a * math.cosh(t), b * math.sinh(t), 0]), t_range=[-1.9, 1.9],
                                 color=WALL, stroke_width=2)
        self.play(Create(asym), FadeIn(cone), Create(hyp), run_time=1.2)
        ts = [0.0, 0.55]
        g1 = Dot(O + np.array([a * math.cosh(ts[0]), b * math.sinh(ts[0]), 0]), color=VCOL[0], radius=0.09)
        g2 = Dot(O + np.array([a * math.cosh(ts[1]), b * math.sinh(ts[1]), 0]), color=VCOL[1], radius=0.09)
        l1 = M(r'\gamma', 32, VCOL[0]).next_to(g1, LEFT, buff=0.1); l2 = M(r"\gamma'", 32, VCOL[1]).next_to(g2, UP, buff=0.1)
        self.play(FadeIn(g1), FadeIn(g2), FadeIn(l1), FadeIn(l2), run_time=0.8)
        st = VGroup(T('stuck:', 26, NEG), M(r"(\gamma,\gamma') \ge 2", 34), T('and neither reflection', 24),
                    T('lowers the height', 24)).arrange(DOWN, aligned_edge=LEFT, buff=0.12)
        panel(st, y=2.2)
        self.play(FadeIn(st), run_time=1.0)
        self.wait(1.5)
        fam = VGroup(*[Dot(O + np.array([a * math.cosh(t), b * math.sinh(t), 0]), color=GOLD, radius=0.06)
                       for t in (-1.65, -1.1, -0.55, 1.1, 1.65)])
        self.play(LaggedStart(*[FadeIn(f, scale=1.5) for f in fam], lag_ratio=0.2), run_time=1.6)
        fl = panel(T('infinitely many roots, in one cone:', 24, GOLD), below=st, buff=0.4)
        fl2 = panel(T('every pairing between them > 0', 24, GOLD), below=fl, buff=0.1)
        self.play(FadeIn(fl), FadeIn(fl2), run_time=0.8)
        self.wait(1.5)
        dy = VGroup(T('Dyer–Deodhar: such a family always has', 24), T('simple roots with pairing ≤ 0', 24)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.1)
        panel(dy, below=fl2, buff=0.4)
        self.play(FadeIn(dy), run_time=0.8)
        x = panel(T('contradiction ✗', 28, NEG), below=dy, buff=0.3)
        self.play(FadeIn(x, scale=1.2), run_time=0.6)
        self.until(end)

        end = self.say('stuck2')
        self.play(FadeOut(Group(*[m for m in self.mobjects if m is not hdr])), run_time=0.6)
        chain = VGroup(
            T('heights are positive; finitely many roots below any height', 26),
            T('⇒  the descent stops', 28, GOLD),
            T('obtuse basis generating the whole reflection group', 26),
            T('⇒  (Dyer) the simple roots of the chamber containing the target', 26, GOLD),
            T('target on the axis  ⇒  (Theorem M) a slice', 26),
            T('⇒  triangular  ⇒  acyclic', 30, GOLD)).arrange(DOWN, aligned_edge=LEFT, buff=0.28).move_to(DOWN * 0.3)
        waits = [1.8, 1.6, 2.5, 3.5, 3.0, 1.0]
        for c, w in zip(chain, waits):
            self.play(FadeIn(c, shift=0.15 * RIGHT), run_time=0.6)
            self.wait(w)
        self.until(end, extra=0.3)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)


class Walk(Narrated):
    def construct(self):
        d, walls, chambers = load_hyper()
        disk = Disk(center=LEFT * 2.6, radius=3.45)
        wg, gg, gold = tessellation(disk, walls, chambers, wall_op=0.45, gold_op=0.3)
        circle = Circle(radius=disk.r, color=INK, stroke_width=2.5).move_to(disk.c)
        axis = Line(disk.pt(-1), disk.pt(1), color=GOLD, stroke_width=3)
        end = self.say('walk1')
        self.play(FadeIn(circle), FadeIn(wg), FadeIn(gg), Create(axis), run_time=1.2)
        hdr = panel(T('Walk along the axis', 30, GOLD), y=2.8)
        sub = panel(T('cross one wall at a time', 24, MUTED), below=hdr, buff=0.15)
        self.play(FadeIn(hdr), FadeIn(sub), run_time=0.6)
        mid = [c for c in gold if c['depth'] <= 4]
        mid.sort(key=lambda c: sum(v.real for v in c['verts']))
        cur = disk.ideal_triangle(mid[0]['verts'], stroke_color=WHITE, stroke_width=5, fill_color=WHITE, fill_opacity=0.35)
        self.play(FadeIn(cur), run_time=0.5)
        per = panel(T('each period of c: n walls', 26), below=sub, buff=0.5)
        self.play(FadeIn(per), run_time=0.5)
        for c in mid[1:]:
            nxt = disk.ideal_triangle(c['verts'], stroke_color=WHITE, stroke_width=5, fill_color=WHITE, fill_opacity=0.35)
            self.play(Transform(cur, nxt), run_time=0.7)
            self.wait(0.25)
        hit = disk.ideal_triangle(mid[len(mid) // 2]['verts'], stroke_color=POS, stroke_width=6, fill_color=POS, fill_opacity=0.5)
        self.play(Transform(cur, hit), run_time=0.8)
        found = panel(VGroup(T('here: coordinates of e₁, …, eₙ', 26, POS), T("= the seed's c-vectors", 26, POS),
                             T('a valid receipt, by construction', 24, MUTED)).arrange(DOWN, aligned_edge=LEFT, buff=0.12), below=per, buff=0.5)
        self.play(FadeIn(found), Flash(disk.pt(0), color=POS, flash_radius=1.0), run_time=1.0)
        aw = panel(badge('axis walk: complete, given Theorem M', GOLD, 24), below=found, buff=0.45)
        self.play(FadeIn(aw), run_time=0.7)
        self.until(end)

        end = self.say('walk2')
        fast = panel(VGroup(T('the faster code: look at cᵐ eₖ for large m;', 22),
                            T('signs settle into an eigenvector\'s pattern', 22),
                            T('(its completeness uses a lemma still only sketched)', 20, MUTED)).arrange(DOWN, aligned_edge=LEFT, buff=0.1),
                     below=aw, buff=0.4)
        self.play(FadeIn(fast), run_time=0.8)
        self.until(end)

        end = self.say('walk3')
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)
        logic = VGroup(T('mutation-acyclic', 30), T('⇒  its seed order produces a receipt', 30, GOLD),
                       T('so:  no receipt at any ordering', 30), T('⇒  not mutation-acyclic', 30, NEG)).arrange(DOWN, aligned_edge=LEFT, buff=0.3)
        logic.move_to(UP * 0.6)
        for i, l in enumerate(logic):
            self.play(FadeIn(l, shift=0.15 * RIGHT), run_time=0.6)
            self.wait(0.9 if i % 2 == 0 else 1.4)
        comp = badge('Every NO is correct  (completeness)', GOLD, 30).next_to(logic, DOWN, buff=0.6)
        self.play(FadeIn(comp, scale=1.1), run_time=0.8)
        self.until(end, extra=0.3)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)
