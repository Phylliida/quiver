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
        l = VGroup(M(r'U(B,\sigma^*)', 40), T('companion world', 22, MUTED)).arrange(DOWN, buff=0.12).move_to(LEFT * 3.8 + UP * 0.9)
        r = VGroup(M(r'\chi_{Q_0}', 44, GOLD), T("Q₀'s world", 22, MUTED)).arrange(DOWN, buff=0.12).move_to(RIGHT * 3.8 + UP * 0.9)
        arr = DoubleArrow(l.get_right(), r.get_left(), buff=0.3, color=GOLD, stroke_width=4)
        al = T('same form, different basis', 24, GOLD).next_to(arr, UP, buff=0.12)
        self.play(FadeIn(l), FadeIn(r), GrowFromCenter(arr), FadeIn(al), run_time=1.2)
        items = VGroup(*[T(s, 24, MUTED) for s in ('lattice', 'reflections', 'Coxeter element', 'axis')]).arrange(RIGHT, buff=0.6)
        items.next_to(arr, DOWN, buff=0.9)
        self.play(LaggedStart(*[FadeIn(i) for i in items], lag_ratio=0.3), run_time=1.6)
        self.until(end)

        end = self.say('miss1b')
        self.play(FadeOut(items), run_time=0.4)
        mp = VGroup(M(r'L:\ e_1 \mapsto (12,6,1),\ \ e_2 \mapsto (1,0,2),\ \ e_3 \mapsto (-12,-1,-20)', 30, GOLD),
                    M(r'x^{\mathsf T}U y = \chi_{Q_0}(Lx,\,Ly):\qquad U_{12} = -58 = \chi_{Q_0}(w_1, w_2)', 30),
                    M(r'L\, s_v\, L^{-1} = s_{Lv}', 30),
                    M(r'L\, c\, L^{-1} = \Phi:\qquad \text{both have char. poly. } x^3 - 17x^2 - 17x + 1', 30),
                    M(r"\lambda_\pm \;\mapsto\; \text{eigenvectors of } Q_0 \ \Rightarrow\ \varphi_s \mapsto \varphi_{u(s)}", 32)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.22).next_to(arr, DOWN, buff=0.75)
        if mp.width > 12.8:
            mp.scale_to_fit_width(12.8)
        for m_, w_ in zip(mp, [4.5, 5.0, 1.8, 6.0, 1.5]):
            self.play(FadeIn(m_, shift=0.1 * RIGHT), run_time=0.6)
            self.wait(w_)
        self.until(end)

        end = self.say('miss2')
        self.play(FadeOut(VGroup(l, r, arr, al, mp)), run_time=0.5)
        checks = VGroup(*[VGroup(Square(0.4, color=INK, stroke_width=2), T(s, 30)).arrange(RIGHT, buff=0.35)
                          for s in ('the descent does not get stuck', 'the descent stops',
                                    'it stops in a golden (acyclic) chamber')]).arrange(DOWN, aligned_edge=LEFT, buff=0.45)
        checks.move_to(DOWN * 0.9)
        for c in checks:
            self.play(FadeIn(c, shift=0.2 * RIGHT), run_time=0.6)
            self.wait(1.2)
        heart = T('← the heart', 26, GOLD).next_to(checks[2], RIGHT, buff=0.3)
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
        ttl = T('the strip:  powers of c applied to the projective vectors', 28, INK).to_edge(UP, buff=0.35)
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
        mp = VGroup(M(r'i \to j \text{ in } Q_0:\quad P_j \to P_i,\ \ P_i \to \tau^{-1}P_j', 30),
                    M(r'P_i = U_0^{-T} e_i', 28, MUTED)).arrange(DOWN, buff=0.15).move_to(DOWN * 0.9)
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
        rule.move_to([3.3, -1.85, 0])
        self.play(FadeIn(rule[0]), FadeIn(rule[1]), run_time=1.0)
        self.wait(3.0)
        pos_l = M(r'p(P_i) = y^-_i/\rho > 0,\qquad q(P_i) = \rho\, y^+_i > 0', 28).next_to(rule, DOWN, buff=0.25).align_to(rule, LEFT)
        self.play(FadeIn(pos_l), run_time=0.8)
        self.wait(3.5)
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
        self.play(FadeOut(VGroup(ax, axl, fq, pdots, rays, rule, pos_l, lean, sch)), run_time=0.6)

        # ---------- cutoffs
        end = self.say('cut1')
        xc = ValueTracker(-3.0)
        cut = always_redraw(lambda: DashedLine([xc.get_value(), Y0 + 1.35, 0], [xc.get_value(), Y0 - 1.35, 0],
                                               color=GOLD, stroke_width=4))
        for k, dd in dots.items():
            dd.add_updater(lambda m, k=k: m.set_color(GOLD if pos[k][0] > xc.get_value() else VCOL[k[1]]).set_opacity(
                1.0 if pos[k][0] > xc.get_value() else 0.45))
        self.play(FadeOut(labs), Create(cut), run_time=0.8)
        ex = VGroup(M(r'\text{on the strip:}\quad \varphi_u > 0 \ \text{ exactly on }\ \{X : u(X) < u\}', 36)).move_to(DOWN * 1.4)
        self.play(FadeIn(ex), run_time=0.8)
        self.wait(3.0)
        sl = T('walking along the axis  =  sliding the cutoff', 28, GOLD).move_to(DOWN * 2.8)
        self.play(FadeIn(sl), run_time=0.6)
        self.play(xc.animate.set_value(2.2), run_time=4.0, rate_func=there_and_back)
        self.play(xc.animate.set_value(-0.9), run_time=1.0)
        self.until(end)

        end = self.say('cut1b')
        self.play(FadeOut(VGroup(ex, sl)), run_time=0.4)
        f1 = M(r'\varphi_u(X) = u\,q(X) - p(X) = q(X)\,\big(u - u(X)\big)', 36).move_to(DOWN * 1.0)
        f2 = T('q > 0 on the strip  ⇒  positive exactly when u(X) < u', 24, MUTED).next_to(f1, DOWN, buff=0.2)
        f3 = M(r'\text{regular } R:\ p(R) < 0 < q(R) \ \Rightarrow\ \varphi_u(R) > 0 \text{ for every } u', 32).next_to(f2, DOWN, buff=0.35)
        self.play(Write(f1), run_time=1.5)
        self.wait(1.5)
        self.play(FadeIn(f2), run_time=0.6)
        self.wait(3.0)
        self.until(end)

        end = self.say('cut2q')
        self.play(FadeOut(VGroup(f1, f2)), run_time=0.4)
        cross0 = [a for a in arrows if pos[a[0]][0] < -0.9 < pos[a[1]][0]]
        qq = T('Which property makes the lit region an acyclic quiver?', 26, GOLD).move_to(DOWN * 1.3)
        self.play(FadeIn(qq), *[Indicate(a[2], color=INK) for a in cross0], run_time=1.0)
        self.until(end)
        self.pause_card(self.beats['cut2q']['pause'], where=[0, -2.6, 0])
        ex = VGroup(qq); sl = VGroup()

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
        self.until(end)

        end = self.say('cut2b')
        self.play(FadeOut(VGroup(ok, slc)), run_time=0.4)
        chain = [T('section Σ', 24, GOLD), M(r'\text{dual basis } \Gamma_\Sigma:\ \chi(x_k,\gamma_l) = \delta_{kl}', 30),
                 M(r'\text{walls of a chamber} = \text{simple roots of } Q_\Sigma', 30),
                 T('each sink/source move reflects one wall', 24), T('triangular Euler matrix', 24, GOLD)]
        reach = VGroup(T('reach Σ from the projectives one sink or source at a time:', 24),
                       T('each move reflects the quiver, so it stays acyclic', 24, GOLD)).arrange(DOWN, buff=0.1).move_to(DOWN * 0.85)
        self.at('cut2b', 'Starting from the projectives')
        self.play(FadeIn(reach[0]), run_time=0.6)
        self.at('cut2b', 'Each move reflects')
        self.play(FadeIn(reach[1]), run_time=0.6)
        row1 = VGroup(chain[0], chain[1]).arrange(RIGHT, buff=0.9).move_to(DOWN * 1.85)
        chain[2].next_to(row1, DOWN, buff=0.45)
        chain[3].next_to(chain[2], DOWN, buff=0.3)
        chain[4].next_to(chain[3], DOWN, buff=0.3)
        arrs = VGroup(Arrow(chain[0].get_right(), chain[1].get_left(), buff=0.12, color=WALL, stroke_width=3),
                      Arrow(chain[1].get_bottom(), chain[2].get_top(), buff=0.08, color=WALL, stroke_width=3))
        self.at('cut2b', 'In the lattice')
        self.play(FadeIn(chain[0]), GrowArrow(arrs[0]), FadeIn(chain[1]), run_time=0.8)
        self.at('cut2b', 'each move also reflects')
        self.play(GrowArrow(arrs[1]), FadeIn(chain[2]), FadeIn(chain[3]), run_time=0.8)
        self.at('cut2b', 'So every slice')
        self.play(FadeIn(chain[4]), run_time=0.6)
        self.until(end, extra=0.3)
        self.remove(reach)
        for d in dots.values():
            d.clear_updaters()
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)


class TheoremM(Narrated):
    def construct(self):
        end = self.say('thm1')
        box = RoundedRectangle(width=11.5, height=2.6, corner_radius=0.25, stroke_color=GOLD, stroke_width=3)
        title = T('Theorem M', 36, GOLD)
        body = VGroup(M(r'X \to Y \text{ an arrow of the strip}', 40),
                      M(r'\Longrightarrow\quad u(X) \;>\; u(Y)', 46, GOLD)).arrange(DOWN, buff=0.3)
        g = VGroup(title, body).arrange(DOWN, buff=0.35).move_to(box)
        VGroup(box, g).move_to(UP * 2.0)
        self.play(Create(box), FadeIn(title), run_time=0.8)
        self.play(Write(body[0]), run_time=1.4)
        self.play(Write(body[1]), run_time=1.0)
        self.at('thm1', 'Every arrow is a translate')
        two = VGroup(M(r'P_j \to P_i:\quad \frac{u(P_i)}{u(P_j)} = \frac{r_i}{r_j}', 32),
                     M(r'P_i \to \tau^{-1}P_j:\quad \frac{u(\tau^{-1}P_j)}{u(P_i)} = \frac{r_j}{\rho^2 r_i}', 32)).arrange(RIGHT, buff=0.8)
        two.next_to(box, DOWN, buff=0.45)
        self.play(FadeIn(two), run_time=0.8)
        self.at('thm1', 'where r is the ratio')
        rdef = M(r'r = y^-/y^+ \ \ (\text{entrywise})', 30, MUTED).next_to(two, DOWN, buff=0.3)
        self.play(FadeIn(rdef), run_time=0.6)
        self.at('thm1', 'So Theorem M says')
        eq = M(r'\text{for every arrow } i \to j \text{ of } Q_0:\qquad r_i \;<\; r_j \;<\; \rho^2\, r_i', 38, GOLD).next_to(rdef, DOWN, buff=0.35)
        self.play(Write(eq), run_time=1.4)
        self.at('thm1', 'The notes also prove')
        app = T('stronger version (all maps, derived category): see the appendix', 22, MUTED).next_to(eq, DOWN, buff=0.35)
        self.play(FadeIn(app), run_time=0.6)
        self.at('thm1', 'Here is a new proof')
        plain = badge('new: an elementary proof, using only y⁺ and y⁻', GOLD, 24).next_to(app, DOWN, buff=0.3)
        self.play(FadeIn(plain), run_time=0.6)
        self.until(end)
        self.play(FadeOut(VGroup(two, rdef, eq, app)), plain.animate.next_to(box, DOWN, buff=0.4), run_time=0.6)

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


class Toolkit(Narrated):
    def construct(self):
        end = self.say('tool1')
        hdr = T('The toolkit (derived category of Q₀)', 34, GOLD).to_edge(UP, buff=0.4)
        self.play(FadeIn(hdr), run_time=0.7)
        items = VGroup(
            VGroup(T('objects:', 26, GOLD), T('representations, possibly shifted:  X[1]', 26)).arrange(RIGHT, buff=0.3),
            VGroup(T('maps:', 26, GOLD), T('what the arrows of the strip record', 26)).arrange(RIGHT, buff=0.3),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.35).move_to([-1.2, 2.0, 0])
        self.wait(3.0)
        for it, w_ in zip(items, [5.0, 3.0]):
            self.play(FadeIn(it, shift=0.1 * RIGHT), run_time=0.6)
            self.wait(w_)
        X, Y, Z, X1 = [M(t_, 40) for t_ in ('X', 'Y', 'Z', 'X[1]')]
        tri = VGroup(X, Y, Z, X1).arrange(RIGHT, buff=1.3).move_to([-1.0, 0.3, 0])
        ars = VGroup(*[Arrow(a.get_right(), b.get_left(), buff=0.15, color=INK, stroke_width=3) for a, b in ((X, Y), (Y, Z), (Z, X1))])
        tl = T('triangle:', 26, GOLD).next_to(tri, LEFT, buff=0.5)
        self.play(FadeIn(tl), FadeIn(tri), Create(ars), run_time=1.2)
        vec = M(r'[Z] = [Y] - [X]', 38, GOLD).next_to(tri, DOWN, buff=0.4)
        self.play(Write(vec), run_time=1.0)
        self.wait(2.0)
        exz = VGroup(T('example in our strip:', 24, MUTED),
                     M(r'P_3 \to P_2:\quad [Z] = (0,1,2) - (0,0,1) = (0,1,1)', 34, VCOL[2])).arrange(DOWN, buff=0.15)
        exz.next_to(vec, DOWN, buff=0.5)
        self.play(FadeIn(exz), run_time=0.8)
        self.until(end)

        end = self.say('tool2')
        self.play(FadeOut(VGroup(items, tri, ars, tl, vec, exz)), run_time=0.5)
        sd = VGroup(T('Serre duality:', 26, GOLD), M(r'\mathrm{Hom}(X, Y[1]) \;\cong\; D\,\mathrm{Hom}(Y, \tau X)', 38)).arrange(RIGHT, buff=0.35)
        sd.move_to([0, 2.4, 0])
        self.play(FadeIn(sd), run_time=0.9)
        # picture: tau X one step left of X; a degree-1 map X -> Y[1] corresponds to Y -> tau X
        y0 = 0.45
        pX, pY, ptX = np.array([2.6, y0, 0]), np.array([0.0, y0 + 1.0, 0]), np.array([-2.6, y0, 0])
        dX = VGroup(Dot(pX, color=VCOL[0], radius=0.1), M('X', 34, VCOL[0]).next_to(pX, DOWN, buff=0.12))
        dtX = VGroup(Dot(ptX, color=VCOL[0], radius=0.1), M(r'\tau X', 34, VCOL[0]).next_to(ptX, DOWN, buff=0.12))
        dY = VGroup(Dot(pY, color=VCOL[2], radius=0.1), M('Y', 34, VCOL[2]).next_to(pY, UP, buff=0.12))
        tau_ar = CurvedArrow(pX + DOWN * 0.55, ptX + DOWN * 0.55, angle=-0.35, color=GOLD, stroke_width=2.5)
        taul = M(r'\tau', 30, GOLD).next_to(tau_ar, DOWN, buff=0.05)
        a0 = DashedLine(pX, pY, color=MUTED, stroke_width=3).add_tip(tip_length=0.18)
        l0 = T('X → Y[1]  (degree 1)', 24, MUTED).next_to(a0.get_center(), UR, buff=0.12)
        a1 = Arrow(pY, ptX, buff=0.14, color=INK, stroke_width=3.5)
        lbl = T('Y → τX', 24).next_to(a1.get_center(), UL, buff=0.12)
        self.play(FadeIn(dX), FadeIn(dY), run_time=0.6)
        self.play(Create(a0), FadeIn(l0), run_time=0.7)
        self.play(Create(tau_ar), FadeIn(taul), FadeIn(dtX), run_time=0.8)
        self.play(GrowArrow(a1), FadeIn(lbl), run_time=0.7)
        self.wait(0.8)
        dr = VGroup(T('directed:', 26, GOLD), T('maps only go forward; no cycles', 26)).arrange(RIGHT, buff=0.35)
        dg = VGroup(T('degrees:', 26, GOLD), T('only 0 and 1 between strip objects', 26)).arrange(RIGHT, buff=0.35)
        VGroup(dr, dg).arrange(DOWN, aligned_edge=LEFT, buff=0.3).move_to([0, -1.6, 0])
        fw = VGroup(*[Arrow([-3 + 1.5 * k, -2.9, 0], [-1.6 + 1.5 * k, -2.9, 0], buff=0.05, color=WALL, stroke_width=3) for k in range(4)])
        back = CurvedArrow(np.array([2.9, -3.1, 0]), np.array([-3.0, -3.1, 0]), angle=-0.45, color=NEG, stroke_width=3)
        bx = T('✗ no cycles', 26, NEG).move_to([0, -3.75, 0])
        self.play(FadeIn(dr), Create(fw), run_time=0.8)
        self.play(Create(back), FadeIn(bx), run_time=0.7)
        self.wait(1.0)
        self.play(FadeIn(dg), run_time=0.7)
        self.until(end)
        sd = VGroup(sd, dX, dY, dtX, tau_ar, taul, a0, l0, a1, lbl, fw, back, bx)

        end = self.say('tool3')
        self.play(FadeOut(VGroup(sd, dr, dg)), run_time=0.5)
        O = np.array([-3.2, -1.0, 0]); S_ = 1.0
        P = lambda x, y: O + S_ * np.array([x, y, 0])
        shade = Polygon(P(0, 0), P(3.2, 0), P(3.2, -2.3), P(0, -2.3), stroke_width=0, fill_color=NEG, fill_opacity=0.18)
        axes = VGroup(Arrow(P(-3.2, 0), P(3.4, 0), buff=0, color=PCOL, stroke_width=3, tip_length=0.2),
                      Arrow(P(0, -2.4), P(0, 3.0), buff=0, color=QCOL, stroke_width=3, tip_length=0.2))
        axl = VGroup(M('p', 30, PCOL).next_to(axes[0], RIGHT, buff=0.08), M('q', 30, QCOL).next_to(axes[1], UP, buff=0.05))
        self.play(Create(axes), FadeIn(axl), run_time=0.8)
        labs = [(P(1.6, 1.4), 'strip', 'p, q > 0', INK), (P(-1.6, 1.4), 'regular', 'p < 0 < q', INK),
                (P(-1.6, -1.2), 'shifted strip', 'p, q < 0', INK), (P(1.6, -1.2), 'empty', 'nothing reachable', NEG)]
        lg = VGroup()
        for pos_, a, b, col in labs:
            g = VGroup(T(a, 26, col), T(b, 20, MUTED)).arrange(DOWN, buff=0.08).move_to(pos_)
            lg.add(g)
        self.play(FadeIn(lg[0]), run_time=0.6); self.wait(1.5)
        dpt = T('(de la Peña–Takane)', 18, MUTED).next_to(lg[1], DOWN, buff=0.08)
        self.play(FadeIn(lg[1]), FadeIn(dpt), run_time=0.6); self.wait(1.5)
        mech = panel(VGroup(T('why: regulars stay representations', 22, MUTED), T('under every power of τ  ⇒  p ≤ 0 ≤ q;', 22, MUTED),
                            T('strict: de la Peña–Takane', 22, MUTED)).arrange(DOWN, aligned_edge=LEFT, buff=0.06), y=-1.6)
        self.play(FadeIn(mech), run_time=0.7); self.wait(8.0)
        self.play(FadeIn(lg[2]), run_time=0.6); self.wait(0.5)
        pp = [(r'P_3', (1.25, 1.95)), (r'P_2', (0.75, 2.35)), (r'P_1', (0.38, 2.7))]
        sdots = VGroup(*[VGroup(Dot(P(*xy), radius=0.07, color=VCOL[2 - k_]), M(nm, 24, VCOL[2 - k_]).next_to(P(*xy), RIGHT, buff=0.1))
                         for k_, (nm, xy) in enumerate(pp)])
        zd = VGroup(Dot(P(-0.75, 2.0), radius=0.08, color=VCOL[2]), M(r'Z = (0,1,1)', 24, VCOL[2]).next_to(P(-0.75, 2.0), LEFT, buff=0.1))
        self.play(FadeIn(sdots), run_time=0.6)
        self.wait(0.6)
        self.play(FadeIn(zd, scale=1.3), run_time=0.7)
        self.wait(2.5)
        hc = VGroup(T('anything receiving a nonzero map', 24), T('from a strip object lies in', 24), T('one of these three places', 24)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.08)
        panel(hc, y=1.2)
        self.play(FadeIn(hc), run_time=0.8)
        self.wait(2.0)
        self.play(FadeIn(shade), FadeIn(lg[3]), run_time=0.8)
        drv = panel(T('this empty quadrant drives the proof', 26, GOLD), below=hc, buff=0.5)
        self.play(FadeIn(drv), run_time=0.6)
        self.until(end, extra=0.3)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)


class ProofM(Narrated):
    def construct(self):
        O = np.array([-5.0, -1.3, 0]); S = 0.92
        TX = -0.4

        def col(m_, y=None, below=None, buff=0.18):
            if m_.width > 5.4:
                m_.scale_to_fit_width(5.4)
            if below is not None:
                m_.next_to(below, DOWN, buff=buff)
            elif y is not None:
                m_.move_to([0, y, 0])
            m_.shift((TX - m_.get_left()[0]) * RIGHT)
            return m_

        def block(items, top_y=None, below=None, buff=0.14):
            g = VGroup(*items).arrange(DOWN, aligned_edge=LEFT, buff=buff)
            return col(g, y=None if below is not None else top_y - g.height / 2, below=below, buff=0.3)

        P = lambda x, y: O + S * np.array([x, y, 0])
        shade = Polygon(P(0, 0), P(4.4, 0), P(4.4, -2.4), P(0, -2.4), stroke_width=0, fill_color=MUTED, fill_opacity=0.18)
        axes = VGroup(Arrow(P(-1.9, 0), P(4.6, 0), buff=0, color=PCOL, stroke_width=3, tip_length=0.2),
                      Arrow(P(0, -2.5), P(0, 3.4), buff=0, color=QCOL, stroke_width=3, tip_length=0.2))
        axl = VGroup(M('p', 32, PCOL).next_to(axes[0], RIGHT, buff=0.08), M('q', 32, QCOL).next_to(axes[1], UP, buff=0.05))
        quad = VGroup(T('strip', 22, INK).move_to(P(3.6, 3.0)), T('regular', 20, MUTED).move_to(P(-1.0, 3.0)),
                      T('shifted', 20, MUTED).move_to(P(-1.0, -1.6)), T('empty', 22, MUTED).move_to(P(2.4, -1.9)))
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
        trk = VGroup()
        for k_, nm in enumerate(('1  exceptional', '2  triangle', '3  shift')):
            box = RoundedRectangle(width=1.75, height=0.48, corner_radius=0.1, stroke_color=WALL, stroke_width=2,
                                   fill_color=GOLD, fill_opacity=0.0)
            trk.add(VGroup(box, T(nm, 20, MUTED).move_to(box)))
        trk.arrange(RIGHT, buff=0.12).move_to([-3.95, 3.55, 0])

        def step_on(k_):
            anims = []
            for i_, t_ in enumerate(trk):
                on = (i_ == k_)
                anims += [t_[0].animate.set_fill(GOLD, opacity=0.85 if on else 0.0),
                          t_[1].animate.set_color(BG if on else (INK if i_ < k_ else MUTED))]
            return anims

        def pt(xy, c_, name, side=UP):
            dd = Dot(P(*xy), radius=0.09, color=c_)
            return VGroup(dd, M(name, 32, c_).next_to(dd, side, buff=0.1))

        # ---------- pf1
        end = self.say('pf1')
        self.play(Create(axes), FadeIn(axl), FadeIn(shade), FadeIn(quad), FadeIn(trk), run_time=1.4)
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

        # ---------- pf2: levels lemma
        end = self.say('pf2')
        lv = block([M(r'A = \tau^{-s}P_i,\qquad B = \tau^{-t}P_j', 30),
                    M(r'\mathrm{Hom}(A,B) = \mathrm{Hom}(P_i,\ \tau^{s-t}P_j)', 30),
                    T('s > t: target is a shifted module,', 24, MUTED),
                    T('which gets no maps from Pᵢ', 24, MUTED),
                    T('so t ≥ s: never an earlier column', 24),
                    M(r'v = \rho^{-2(t-s)}\,\frac{u(P_j)}{u(P_i)} \le \Omega', 32, NEG)], below=vdef)
        self.wait(2.0)
        for k, l_ in enumerate(lv):
            self.play(FadeIn(l_, shift=0.1 * RIGHT), run_time=0.6)
            self.wait([4.5, 4.5, 2.5, 2.5, 3.5, 1.0][k])
        self.play(Create(ceil), FadeIn(ceill), run_time=0.8)
        self.until(end)

        # ---------- pf3: the engine
        end = self.say('pf3')
        self.play(FadeOut(lv), run_time=0.4)
        eng = col(VGroup(T('the engine:', 24, GOLD), badge('violation ⇒ one at least ρ² times bigger', GOLD, 24)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.12), below=vdef, buff=0.4)
        self.play(FadeIn(eng), run_time=0.8)
        self.wait(1.5)
        for v_ in (2.4, 3.6, 5.2):
            self.play(lvl.animate.set_value(v_), run_time=0.6)
        boom = T('contradiction', 26, NEG).move_to([4.3, -0.9, 0])
        self.play(FadeIn(boom, scale=1.3), Flash(ceil.get_center(), color=NEG), run_time=0.8)
        self.play(lvl.animate.set_value(1.2), FadeOut(boom), run_time=0.6)
        self.until(end)

        # ---------- pf4: step 1
        end = self.say('pf4')
        self.play(FadeOut(eng), run_time=0.4)
        s1 = block([T('Step 1: k maximal, Hom(A, τᵏB) ≠ 0', 24, GOLD),
                    T("B′ = τᵏB: u up by ρ²ᵏ, v only grows", 24),
                    VGroup(M(r"\mathrm{Hom}(B',A)=0", 28), T('directed', 20, MUTED)).arrange(RIGHT, buff=0.25),
                    M(r"\mathrm{Hom}(B',A[1]) \cong D\,\mathrm{Hom}(A,\tau B')", 28),
                    T('    = 0 by the maximality of k', 22, MUTED),
                    M(r"\mathrm{Hom}(A,B'[1]) \cong D\,\mathrm{Hom}(B',\tau A)", 28),
                    T('    = 0, else a cycle A → B′ → τA → A', 22, MUTED),
                    T('⇒ exceptional pair, degree 0 only', 24, GOLD)], below=vdef)
        bp = pt(Bp, PCOL, "B'", RIGHT)
        path = ArcBetweenPoints(b[0].get_center(), bp[0].get_center(), angle=-0.5, color=PCOL, stroke_width=2)
        self.play(*step_on(0), FadeIn(s1[0]), run_time=0.6)
        mid = Dot(P(2.7, 1.75), radius=0.07, color=PCOL)
        self.play(FadeIn(mid), Transform(mp, Arrow(a[0].get_center(), mid.get_center(), buff=0.12, color=INK, stroke_width=3)), run_time=0.8)
        self.wait(0.4)
        self.play(FadeIn(bp), Transform(mp, Arrow(a[0].get_center(), bp[0].get_center(), buff=0.12, color=INK, stroke_width=3)), run_time=0.8)
        ghost = Dot(P(4.1, 1.45), radius=0.07, color=MUTED)
        gl_ = Arrow(a[0].get_center(), ghost.get_center(), buff=0.12, color=NEG, stroke_width=2)
        gx_ = T('✗ no map', 20, NEG).next_to(ghost, UP, buff=0.08)
        self.play(FadeIn(ghost), GrowArrow(gl_), FadeIn(gx_), run_time=0.8)
        self.wait(2.0)
        self.play(FadeOut(VGroup(ghost, gl_, gx_, mid)), run_time=0.4)
        self.play(FadeIn(s1[1]), Create(path), FadeOut(mp), run_time=1.0)
        mp2 = Arrow(a[0].get_center(), bp[0].get_center(), buff=0.12, color=INK, stroke_width=3)
        self.play(GrowArrow(mp2), lvl.animate.set_value(2.0), run_time=0.8)
        self.wait(3.5)
        for l_, w_ in zip(s1[2:], [4.5, 3.5, 3.5, 3.5, 3.5, 1.0]):
            self.play(FadeIn(l_, shift=0.1 * RIGHT), run_time=0.6)
            self.wait(w_)
        self.until(end)

        # ---------- pf4b: Kronecker
        end = self.say('pf4b')
        self.play(FadeOut(s1), run_time=0.4)
        kr = block([T('if dim Hom(A, B′) = m ≥ 2:', 24, NEG),
                    T('a copy of the m-Kronecker category', 24, NEG),
                    VGroup(M(r'[E_{j+1}] = m[E_j] - [E_{j-1}]', 28), M(r'A \to E_j \ne 0', 28)).arrange(RIGHT, buff=0.35),
                    T("ψ(Eⱼ) on rays through B′ − tA", 24),
                    T('misses "regular", crosses "empty"', 24),
                    T('⇒ each Eⱼ: strip or shifted strip', 24),
                    T('strip: u ≥ u(B′), yet u → 0 going right', 22, MUTED),
                    T('shifted: by Serre, u → ∞ going left', 22, MUTED),
                    T('both impossible  ⇒  m = 1', 24, GOLD)], below=vdef, buff=0.1)
        kl = DashedLine(P(*Bp), P(Bp[0] - 2.3 * A[0], Bp[1] - 2.3 * A[1]), color=NEG, stroke_width=3)
        tj = [0, 1 / 2, 2 / 3, 3 / 4, 4 / 5]
        kpts = VGroup(*[Dot(P(Bp[0] - t * A[0], Bp[1] - t * A[1]), radius=0.06, color=NEG) for t in tj])
        krays = VGroup(*[DashedLine(P(0, 0), P((Bp[0] - t * A[0]) * 1.25, (Bp[1] - t * A[1]) * 1.25), color=NEG,
                                    stroke_width=1.2, stroke_opacity=0.7) for t in tj])
        klab = M(r'E_1, E_2, \dots', 26, NEG).next_to(kpts[0], UP, buff=0.12)
        waits = [2.5, 3.5, 9.0, 4.5, 6.0, 3.5, 6.0, 5.5, 0.5]
        for k, l_ in enumerate(kr):
            anims = [FadeIn(l_, shift=0.1 * RIGHT)]
            if k == 3:
                anims += [Create(kl), LaggedStart(*[FadeIn(d) for d in kpts], lag_ratio=0.2), Create(krays), FadeIn(klab)]
            if k == 4:
                anims += [shade.animate.set_fill(NEG, opacity=0.25)]
            self.play(*anims, run_time=0.7)
            self.wait(waits[k])
        self.play(FadeOut(VGroup(kl, kpts, krays, klab)), shade.animate.set_fill(MUTED, opacity=0.18), run_time=0.6)
        self.until(end)

        # ---------- pf5q: step 2, the question
        end = self.say('pf5q')
        self.play(FadeOut(kr), FadeOut(path), FadeOut(b), *step_on(1), run_time=0.5)
        q5 = col(VGroup(T('Step 2: a triangle', 24, GOLD), M(r"A \to B' \to Z \to A[1]", 30), M(r"[Z] = [B'] - [A]", 30),
                        T('Where can Z live?', 28, GOLD)).arrange(DOWN, aligned_edge=LEFT, buff=0.15), below=vdef, buff=0.3)
        for x_ in q5:
            self.play(FadeIn(x_), run_time=0.5)
            self.wait(1.2)
        self.until(end)
        self.pause_card(self.beats['pf5q']['pause'], where=[2.2, -2.9, 0])
        self.play(FadeOut(q5), run_time=0.3)

        # ---------- pf5: step 2
        end = self.say('pf5')
        s2 = block([T('Step 2: a triangle', 24, GOLD),
                    VGroup(M(r"A \to B' \to Z \to A[1]", 28), M(r"[Z] = [B'] - [A]", 28)).arrange(RIGHT, buff=0.35),
                    T('B′ → Z ≠ 0 ⇒ Z: strip, regular, shifted', 24),
                    T('regular ⇒ u(B′) < u(A)   ✗', 24, NEG),
                    T('strip: (A, B′, Z); else Z = D[1]: (D, A, B′)', 22),
                    T('middle = sum ⇒ its u lies between', 24),
                    T('⇒ outer ratio ≥ v', 24, GOLD)], below=vdef)
        Zv = (Bp[0] - A[0], Bp[1] - A[1])
        self.play(FadeIn(s2[0]), FadeIn(s2[1]), FadeIn(s2[2]), run_time=0.8)
        self.wait(5.5)
        ghost = pt((-1.3, 1.2), NEG, 'Z?', LEFT)
        gx = T('✗', 34, NEG).next_to(ghost, DOWN, buff=0.05)
        self.play(FadeIn(s2[3]), FadeIn(ghost), FadeIn(gx), run_time=0.8)
        self.wait(8.0)
        self.play(FadeOut(VGroup(ghost, gx)), run_time=0.4)
        z = pt(Zv, VCOL[2], 'Z', DOWN)
        para = VGroup(DashedLine(P(0, 0), P(*Zv), color=VCOL[2], stroke_width=2),
                      DashedLine(P(*Zv), P(*Bp), color=MUTED, stroke_width=1.5),
                      DashedLine(P(0, 0), P(*A), color=MUTED, stroke_width=1.5))
        self.play(FadeIn(s2[4]), Create(para), FadeIn(z), run_time=1.0)
        self.wait(7.5)
        self.play(FadeIn(s2[5]), run_time=0.6)
        self.wait(4.0)
        self.play(FadeIn(s2[6]), lvl.animate.set_value(2.6), run_time=0.7)
        self.until(end)

        # ---------- pf6: step 3
        end = self.say('pf6')
        self.play(FadeOut(s2), *step_on(2), run_time=0.4)
        s3 = block([T('Step 3: call them Z₁ → Z₂ → Z₃', 24, GOLD),
                    T('Z₃ → Z₁[1] ≠ 0 (Z₂ indecomposable)', 24),
                    M(r'\text{Serre: } \mathrm{Hom}(\tau^{-1}Z_1, Z_3) \ne 0', 30),
                    M(r'u(\tau^{-1}Z_1) = u(Z_1)/\rho^2', 30),
                    M(r'\Rightarrow\ v_{\text{new}} \ge \rho^2 v', 32, GOLD)], below=vdef)
        for k, l_ in enumerate(s3):
            self.play(FadeIn(l_, shift=0.1 * RIGHT), run_time=0.6)
            self.wait([2.5, 4.5, 6.5, 2.5, 3.0][k])
        for v_ in (3.5, 4.3, 5.4):
            self.play(lvl.animate.set_value(v_), run_time=0.7)
            self.wait(0.3)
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
        a, b = 1.3, 1.3 * k
        hyp = ParametricFunction(lambda t: O + np.array([a * math.cosh(t), b * math.sinh(t), 0]), t_range=[-1.9, 1.9],
                                 color=WALL, stroke_width=2)
        ts = [0.0, 0.55]
        g1 = Dot(O + np.array([a * math.cosh(ts[0]), b * math.sinh(ts[0]), 0]), color=VCOL[0], radius=0.09)
        g2 = Dot(O + np.array([a * math.cosh(ts[1]), b * math.sinh(ts[1]), 0]), color=VCOL[1], radius=0.09)
        l1 = M(r'\gamma', 32, VCOL[0]).next_to(g1, LEFT, buff=0.1); l2 = M(r"\gamma'", 32, VCOL[1]).next_to(g2, UP, buff=0.1)
        self.play(Create(hyp), FadeIn(g1), FadeIn(g2), FadeIn(l1), FadeIn(l2), run_time=1.0)
        st = VGroup(T('stuck: pairing α > 0, heights h, h′,', 24, NEG), T('and neither move lowers a height:', 24, NEG),
                    M(r"|h - \alpha h'| \ge h,\qquad |h' - \alpha h| \ge h'", 32),
                    M(r"\Rightarrow\ \alpha h' \ge 2h,\quad \alpha h \ge 2h' \ \Rightarrow\ \alpha \ge 2", 32, GOLD)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.15)
        panel(st, y=1.6)
        for k_, x in enumerate(st):
            self.play(FadeIn(x, shift=0.1 * RIGHT), run_time=0.6)
            self.wait([1.0, 2.5, 3.0, 1.0][k_])
        self.until(end)

        end = self.say('stuck1b')
        a2 = VGroup(T('α = 2:', 24, GOLD), M(r"\gamma + 2k(\gamma-\gamma'),\ \text{all the same height}", 28)).arrange(RIGHT, buff=0.2)
        a2b = T('infinitely many roots of one height: impossible', 22, NEG)
        g_a2 = VGroup(a2, a2b).arrange(DOWN, aligned_edge=LEFT, buff=0.1)
        panel(g_a2, below=st, buff=0.4)
        hl2 = DashedLine([-6.6, -3.2, 0], [-0.4, -3.2, 0], color=GOLD, stroke_width=2)
        hl2l = T('height h', 20, GOLD).next_to(hl2, UP, buff=0.08).align_to(hl2, LEFT)
        row2 = VGroup(*[Dot([-6.0 + 1.3 * k_, -3.2, 0], radius=0.07, color=VCOL[0] if k_ == 0 else GOLD) for k_ in range(5)])
        row2l = VGroup(M(r'\gamma', 26, VCOL[0]).next_to(row2[0], DOWN, buff=0.1),
                       *[M(r'\gamma{+}%dv' % (2 * k_), 24, GOLD).next_to(row2[k_], DOWN, buff=0.1) for k_ in range(1, 5)])
        self.play(FadeIn(g_a2), Create(hl2), FadeIn(hl2l), run_time=0.8)
        self.play(LaggedStart(*[FadeIn(d) for d in row2], lag_ratio=0.25), FadeIn(row2l), run_time=1.6)
        self.wait(8.5)
        self.play(FadeOut(VGroup(hl2, hl2l, row2, row2l)), run_time=0.4)
        asym = VGroup(Line(O + np.array([-0.5, -0.5 * k, 0]), O + np.array([5.0, 5.0 * k, 0]), color=MUTED, stroke_width=2),
                      Line(O + np.array([-0.5, 0.5 * k, 0]), O + np.array([5.0, -5.0 * k, 0]), color=MUTED, stroke_width=2))
        cone = Polygon(O, O + np.array([5.0, 5.0 * k, 0]), O + np.array([5.0, -5.0 * k, 0]), stroke_width=0,
                       fill_color=POS, fill_opacity=0.1)
        fam = VGroup(*[Dot(O + np.array([a * math.cosh(t), b * math.sinh(t), 0]), color=GOLD, radius=0.06)
                       for t in (-1.65, -1.1, -0.55, 1.1, 1.65)])
        a3 = VGroup(T('α ≥ 3:', 24, GOLD), T('infinitely many roots in one cone,', 22), T('all pairings between them > 0', 22)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.08)
        panel(a3, below=g_a2, buff=0.35)
        self.play(Create(asym), FadeIn(cone), LaggedStart(*[FadeIn(f, scale=1.5) for f in fam], lag_ratio=0.2), FadeIn(a3), run_time=1.6)
        self.wait(8.0)
        pa, pb = fam[1], fam[3]
        link = ArcBetweenPoints(pa.get_center(), pb.get_center(), angle=-0.6, color=POS, stroke_width=3)
        ll = M(r'(x, x\prime) > 0', 26, POS).next_to(link, RIGHT, buff=0.1)
        self.play(Create(link), FadeIn(ll), Indicate(pa, color=POS), Indicate(pb, color=POS), run_time=1.0)
        dy = panel(VGroup(T('Dyer–Deodhar: two simple roots', 24), T('with pairing ≤ 0 must exist', 24), T('but every pair here is > 0  ✗', 24, NEG)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.08), below=a3, buff=0.3)
        self.play(FadeIn(dy), run_time=0.8)
        self.until(end)

        end = self.say('stuck2')
        self.play(FadeOut(Group(*[m_ for m_ in self.mobjects if m_ is not hdr])), run_time=0.6)
        chain = VGroup(
            T('positive roots = non-negative integer sums of simple roots,', 26),
            T('each of positive height  ⇒  finitely many below any height', 26),
            T('⇒  the descent stops', 28, GOLD),
            T('obtuse basis generating the whole reflection group', 26),
            T('⇒  (Dyer) the simple roots of the chamber containing the target', 26, GOLD),
            T('target on the axis  ⇒  (Theorem M) a slice', 26),
            T('⇒  triangular  ⇒  acyclic', 30, GOLD)).arrange(DOWN, aligned_edge=LEFT, buff=0.28).move_to(DOWN * 0.3)
        waits = [2.5, 3.0, 1.6, 2.5, 3.5, 3.0, 1.0]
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
        per = panel(VGroup(T('each period of c: n walls', 26), T('(one per row: τ multiplies u by ρ²)', 22, MUTED)).arrange(DOWN, aligned_edge=LEFT, buff=0.08), below=sub, buff=0.5)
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

        end = self.say('walk1b')
        self.play(FadeOut(VGroup(per, found, aw)), run_time=0.4)
        why = panel(VGroup(T('why it must appear:', 28, GOLD),
                           T('Q₁: acyclic, in the class,', 26),
                           T('its simple roots on the axis', 26),
                           T("there: coordinates = c-vectors", 26, POS),
                           T('one period covers all chambers', 26),
                           T('up to powers of c  →  cᵐ', 26)).arrange(DOWN, aligned_edge=LEFT, buff=0.14),
                    below=sub, buff=0.4)
        for k_, l_ in enumerate(why):
            self.play(FadeIn(l_, shift=0.1 * RIGHT), run_time=0.5)
            self.wait([1.5, 4.0, 5.0, 8.0, 5.0, 4.5][k_])
        self.until(end)
        aw = why

        end = self.say('walk2')
        self.play(FadeOut(why), run_time=0.3)
        fast = panel(VGroup(T('the faster code: cᵐ eₖ for large m;', 24),
                            T("signs settle to an eigenvector's pattern", 24),
                            T('(its completeness lemma is now proved,', 22, MUTED),
                            T('using a theorem of Fu and Keller)', 22, MUTED)).arrange(DOWN, aligned_edge=LEFT, buff=0.1),
                     below=sub, buff=0.6)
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
