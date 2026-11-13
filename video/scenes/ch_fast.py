"""Chapter 6: making it fast (Theorem P, Selection, ACCEL, Conjecture UG, correctness of the fast version)."""
from common import *

SEL = json.load(open(os.path.join(DATA, 'select5.json')))
B5 = SEL['B']
POS5 = [np.array(p) for p in ([-5.2, 0.2, 0], [-3.6, 1.9, 0], [-2.2, 0.0, 0], [-0.6, -1.2, 0], [1.0, -2.3, 0])]


def orient_mob(O, pos, color=INK, sw=4):
    """arrows of an orientation (pairs (x, y): x -> y) between vertex positions."""
    g = VGroup(); d = {}
    for (x, y) in O:
        a = Arrow(pos[x], pos[y], buff=0.36, stroke_width=sw, tip_length=0.22, color=color,
                  max_tip_length_to_length_ratio=0.15)
        g.add(a); d[(min(x, y), max(x, y))] = a
    g.by_edge = d
    return g


def verts_mob(pos, r=0.3):
    g = VGroup()
    for i, p in enumerate(pos):
        c = Circle(radius=r, color=VCOL[i], stroke_width=3, fill_color=BG, fill_opacity=1).move_to(p)
        g.add(VGroup(c, T(str(i + 1), 24, VCOL[i]).move_to(p)))
    return g


class FastIntro(Narrated):
    def construct(self):
        end = self.say('fast1')
        ttl = T('Decidable is not the same as fast', 36, GOLD).to_edge(UP, buff=0.5)
        self.play(FadeIn(ttl), run_time=0.8)
        self.wait(2.0)
        c1 = VGroup(T('bottleneck 1', 24, MUTED), M(r'n!\ \text{orderings}', 44, NEG)).arrange(DOWN, buff=0.2)
        c2 = VGroup(T('bottleneck 2', 24, MUTED), T('descent: steps ∝ arrow counts', 30, NEG)).arrange(DOWN, buff=0.2)
        cards = VGroup(c1, c2).arrange(RIGHT, buff=1.4).move_to(UP * 1.0)
        boxes = VGroup(*[SurroundingRectangle(c, buff=0.35, corner_radius=0.15, color=WALL) for c in cards])
        self.play(Create(boxes[0]), FadeIn(c1), run_time=0.8)
        self.wait(2.5)
        self.play(Create(boxes[1]), FadeIn(c2), run_time=0.8)
        self.wait(3.5)
        poly = VGroup(T('polynomial time  =  polynomial in', 28),
                      M(r'n \quad\text{and}\quad \log \beta \ (\text{digits of the largest arrow count})', 34, GOLD)).arrange(DOWN, buff=0.2)
        poly.move_to(DOWN * 1.6)
        self.play(FadeIn(poly), run_time=0.8)
        self.wait(3.0)
        fix = VGroup(T('bottleneck 1: removed (Theorem P + Selection)', 24, GOLD),
                     T('bottleneck 2: removed assuming one conjecture (UG)', 24, PCOL)).arrange(DOWN, buff=0.15).move_to(DOWN * 3.1)
        self.play(FadeIn(fix[0]), run_time=0.6)
        self.wait(1.5)
        self.play(FadeIn(fix[1]), run_time=0.6)
        self.until(end, extra=0.3)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)


class ProperOrders(Narrated):
    def construct(self):
        q = quiver_mob(B5, POS5, wsize=24)
        end = self.say('fast2')
        hdr = T('Theorem P: only proper orderings matter', 32, GOLD).to_edge(UP, buff=0.4)
        self.play(FadeIn(hdr), FadeIn(q), run_time=1.0)
        lines = VGroup(T('close a seed order into a circle:', 26),
                       T('it is the totally proper cyclic ordering', 26),
                       T('of Fomin and Neville', 24, MUTED),
                       T('chordless cycles wind 1 (oriented)', 26, GOLD),
                       T('or 0 (not oriented)', 26, GOLD),
                       T('no such ordering  ⇒  NO  (Neville)', 26, NEG)).arrange(DOWN, aligned_edge=LEFT, buff=0.12)
        panel(lines, y=0.9)
        for k, l in enumerate(lines):
            self.play(FadeIn(l, shift=0.1 * RIGHT), run_time=0.5)
            self.wait([0.5, 1.0, 1.5, 0.8, 2.0, 2.5][k])
        self.until(end)

        end = self.say('fast3')
        self.play(FadeOut(lines), run_time=0.4)
        lam0 = [1, 4, 3, 2, 0]
        C0 = np.array([3.9, 0.2, 0]); R = 2.0
        circ = Circle(radius=R, color=WALL, stroke_width=2).move_to(C0)
        ang = {v: math.pi / 2 - 2 * math.pi * k / 5 for k, v in enumerate(lam0)}       # clockwise
        cpos = {v: C0 + R * np.array([math.cos(ang[v]), math.sin(ang[v]), 0]) for v in lam0}
        cdots = VGroup(*[VGroup(Dot(cpos[v], radius=0.1, color=VCOL[v]),
                                T(str(v + 1), 24, VCOL[v]).move_to(C0 + (R + 0.35) * np.array([math.cos(ang[v]), math.sin(ang[v]), 0])))
                         for v in lam0])
        ol = T('candidate order (clockwise)', 22, MUTED).next_to(circ, UP, buff=0.5)
        self.play(Create(circ), FadeIn(cdots), FadeIn(ol), run_time=1.0)
        tri = [(0, 1), (1, 2), (2, 0)]
        self.play(*[Indicate(q.edges[(min(a, b), max(a, b))], color=GOLD) for a, b in tri], run_time=1.0)
        # tracer: follow the triangle along its arrows, moving clockwise on the circle
        tracer = Dot(cpos[0], radius=0.13, color=GOLD)
        self.add(tracer)
        cnt = VGroup(T('wraps:', 26), Integer(0, font_size=36, color=GOLD)).arrange(RIGHT, buff=0.2).next_to(circ, DOWN, buff=0.45)
        self.play(FadeIn(cnt), run_time=0.4)
        idx = {v: k for k, v in enumerate(lam0)}
        total = 0
        for a, b in tri:
            steps = (idx[b] - idx[a]) % 5
            a0 = ang[a]; a1 = a0 - 2 * math.pi * steps / 5
            arc = Arc(radius=R, start_angle=a0, angle=a1 - a0, arc_center=C0, color=GOLD, stroke_width=5)
            self.play(MoveAlongPath(tracer, arc), Create(arc), run_time=1.0 + 0.25 * steps)
            total += steps
            if total >= 5 and cnt[1].get_value() == 0:
                self.play(cnt[1].animate.set_value(1), run_time=0.3)
        self.wait(1.0)
        cls = panel(VGroup(T('classes = edge orientations:', 24, MUTED), T('%d here' % SEL['classes'], 30, GOLD)).arrange(
            RIGHT, buff=0.25), y=-3.1)
        cls.move_to([-2.4, -3.2, 0])
        self.play(FadeIn(cls), run_time=0.7)
        self.wait(4.0)
        pt = T('one class in polynomial time: a rational solve + shortest paths', 22, MUTED).to_edge(DOWN, buff=0.25)
        self.play(FadeIn(pt), run_time=0.6)
        self.until(end, extra=0.3)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)


class Selection(Narrated):
    def construct(self):
        rows = SEL['rows']
        start = rows[0]; O0 = [tuple(e) for e in start['O']]; s0 = start['signs']
        Op = [tuple(e) for e in SEL['Oplus']]
        verts = verts_mob(POS5)
        arrows = orient_mob(O0, POS5)

        def badges(signs):
            g = VGroup()
            for i, s in enumerate(signs):
                b = Circle(radius=0.2, color=POS if s > 0 else NEG, fill_color=POS if s > 0 else NEG, fill_opacity=0.9, stroke_width=0)
                b.move_to(POS5[i] + np.array([0.33, 0.33, 0]))
                g.add(VGroup(b, T('+' if s > 0 else '−', 22, BG).move_to(b)))
            return g

        end = self.say('fast4')
        hdr = T('Selection: one class, by a sign rule', 32, GOLD).to_edge(UP, buff=0.4)
        self.play(FadeIn(hdr), FadeIn(verts), Create(arrows), run_time=1.0)
        many = panel(M(r'\text{triangle} + \text{tail of length } t:\ \ 3\cdot 2^t \text{ classes}', 30), y=2.5)
        self.play(FadeIn(many), run_time=0.7)
        self.wait(4.0)
        zdef = panel(VGroup(T('Perron vector at any class:', 24, MUTED),
                            M(r'z = X_O^{-\mathsf T}\lambda_+ \qquad (X_O + \rho X_O^{\mathsf T})\,z = 0', 30)).arrange(DOWN, aligned_edge=LEFT, buff=0.12),
                     below=many, buff=0.45)
        self.play(FadeIn(zdef), run_time=0.8)
        bd = badges(s0)
        self.play(LaggedStart(*[FadeIn(b, scale=1.4) for b in bd], lag_ratio=0.15), run_time=1.2)
        self.wait(1.5)
        fl = panel(VGroup(T('flip a source to a sink:', 24, MUTED), M(r'z_x \mapsto -\rho\, z_x', 34, GOLD)).arrange(RIGHT, buff=0.25),
                   below=zdef, buff=0.45)
        self.play(FadeIn(fl), Flash(POS5[0], color=GOLD, flash_radius=0.5), run_time=0.8)
        self.until(end)

        end = self.say('fast5')
        thm = panel(VGroup(T('Selection theorem:', 26, GOLD),
                           T('exactly one class passes the sign test:', 24),
                           T('the one whose Perron vector is one-signed', 24)).arrange(DOWN, aligned_edge=LEFT, buff=0.1),
                    below=fl, buff=0.5)
        self.play(FadeIn(thm), run_time=0.8)
        self.wait(6.0)
        rule = panel(VGroup(T('Perron rule: reverse every edge', 26, GOLD), T('between opposite signs', 26, GOLD)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.06), below=thm, buff=0.35)
        self.play(FadeIn(rule), run_time=0.6)
        opp = [(min(x, y), max(x, y)) for (x, y) in O0 if s0[x] != s0[y]]
        self.play(*[Indicate(arrows.by_edge[e], color=GOLD, scale_factor=1.1) for e in opp], run_time=1.0)
        new_arrows = orient_mob(Op, POS5, color=GOLD)
        anims = []
        for e in arrows.by_edge:
            if e in opp:
                anims += [FadeOut(arrows.by_edge[e]), FadeIn(new_arrows.by_edge[e])]
            else:
                anims += [Transform(arrows.by_edge[e], new_arrows.by_edge[e].copy().set_color(INK))]
        newb = badges([1] * 5)
        self.play(*anims, Transform(bd, newb), run_time=1.4)
        res = VGroup(T('%d edges flipped' % len(opp), 26, GOLD), T('all signs +  ⇒  the passing class', 26, POS)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.1).move_to([-2.6, -3.2, 0])
        self.play(FadeIn(res), run_time=0.7)
        cnt = VGroup(T('%d classes' % SEL['classes'], 26, MUTED), T('→  1', 30, GOLD)).arrange(RIGHT, buff=0.2).next_to(res, RIGHT, buff=0.8)
        self.play(FadeIn(cnt), run_time=0.6)
        self.until(end)

        end = self.say('fast6')
        self.play(FadeOut(VGroup(many, zdef, fl, thm, rule)), run_time=0.5)
        why = VGroup(M(r'z_x \;=\; \kappa\,\rho\; p(d_x)', 38, GOLD),
                     T('d = dual basis of the c-vectors', 24),
                     T('= − classes of the pieces of a cluster-tilting', 24),
                     T('  object (Fu–Keller)', 24, MUTED),
                     T('far along the strip: every piece is regular', 24),
                     T('or shifted, where p < 0  ⇒  one sign', 24),
                     T('no Theorem M  ⇒  failures are new NO certificates', 24, NEG)).arrange(DOWN, aligned_edge=LEFT, buff=0.14)
        panel(why, y=0.7)
        waits = [3.5, 2.0, 2.0, 2.5, 2.5, 3.0, 1.0]
        for l, w in zip(why, waits):
            self.play(FadeIn(l, shift=0.1 * RIGHT), run_time=0.5)
            self.wait(w)
        self.until(end, extra=0.3)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)


class SlowDescent(Narrated):
    def construct(self):
        end = self.say('fast7')
        hdr = T('The descent can be slow', 32, GOLD).to_edge(UP, buff=0.4)
        cost = VGroup(T('selection: polynomial', 26, GOLD),
                      T('(characteristic polynomial, its largest root, a few signs)', 22, MUTED)).arrange(DOWN, buff=0.1).next_to(hdr, DOWN, buff=0.35)
        self.play(FadeIn(hdr), FadeIn(cost), run_time=0.9)
        self.wait(5.0)
        k = 1000
        Bt = from_upper([k + 2, -k, 2], 3)
        tpos = [np.array(p) * 0.85 + np.array([-3.8, -0.9, 0]) for p in ([-1.6, -1.1, 0], [0.0, 1.4, 0], [1.6, -1.1, 0])]
        qt = quiver_mob(Bt, tpos, wsize=24)
        self.play(FadeIn(qt), run_time=0.8)
        kl = M(r'k = 1000', 32).next_to(qt, DOWN, buff=0.4)
        self.play(FadeIn(kl), run_time=0.4)
        cnt = VGroup(T('plain descent steps:', 26), Integer(0, font_size=40, color=NEG)).arrange(RIGHT, buff=0.25)
        panel(cnt, y=0.4)
        self.play(FadeIn(cnt), run_time=0.4)
        self.play(cnt[1].animate.set_value(500), run_time=3.0, rate_func=linear)
        lb = panel(VGroup(T('at least k/2 steps (proved)', 24, NEG), T('= the mutation distance, but', 24, MUTED),
                          T('exponential in the number of digits', 24, NEG)).arrange(DOWN, aligned_edge=LEFT, buff=0.08), below=cnt, buff=0.35)
        self.play(FadeIn(lb), run_time=0.7)
        self.until(end)

        end = self.say('fast8')
        self.play(FadeOut(VGroup(cost, lb, kl)), run_time=0.4)
        # a vector sliding one step at a time
        y0 = 1.5
        line = Line([-6.4, y0, 0], [0.4, y0, 0], color=WALL, stroke_width=2)
        ticks = VGroup(*[Dot([-6.2 + 0.32 * j, y0, 0], radius=0.04, color=MUTED) for j in range(21)])
        mv = Dot([-6.2, y0, 0], radius=0.11, color=NEG)
        sl = T('one basis vector slides by the same isotropic vector each step', 22, MUTED).next_to(line, DOWN, buff=0.25).align_to(line, LEFT)
        self.play(FadeOut(qt), Create(line), FadeIn(ticks), FadeIn(mv), FadeIn(sl), run_time=0.8)
        for j in range(1, 9):
            self.play(mv.animate.move_to([-6.2 + 0.32 * j, y0, 0]), run_time=0.22)
        jump = ArcBetweenPoints(mv.get_center(), np.array([-6.2 + 0.32 * 20, y0, 0]), angle=-1.2, color=GOLD, stroke_width=4)
        jl = T('ACCEL: one closed-form jump', 24, GOLD).next_to(jump, UP, buff=0.05)
        self.play(Create(jump), mv.animate.move_to([-6.2 + 0.32 * 20, y0, 0]).set_color(GOLD), FadeIn(jl), run_time=1.0)
        thick = VGroup(T('thick move: heights at least halve', 24), T('→ only logarithmically many', 22, MUTED),
                       T('thin runs: short, except inside an affine piece', 24), T('(pairing −2 or an affine diagram) → jump,', 22, MUTED),
                       T('like a Euclidean division', 22, MUTED)).arrange(DOWN, aligned_edge=LEFT, buff=0.08)
        thick.move_to([-3.0, -1.5, 0])
        for kk, l in enumerate(thick):
            self.play(FadeIn(l, shift=0.1 * RIGHT), run_time=0.5)
            self.wait([2.5, 1.5, 2.5, 2.0, 1.5][kk])
        tri = panel(VGroup(T('triangle (k+2, 2, k):', 24), T('1–2 macro-steps for every k ≤ 400,000', 24, GOLD)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.1), below=cnt, buff=0.6)
        self.play(FadeIn(tri), run_time=0.7)
        self.until(end)

        end = self.say('fast9')
        self.play(FadeOut(VGroup(line, ticks, mv, sl, jump, jl, thick, tri, cnt, hdr)), run_time=0.5)
        r3 = VGroup(T('Theorem (rank 3):', 28, GOLD), M(r'\#\text{macro-steps} \;\le\; 6X^2 + 20X + 5', 44),
                    M(r'X = \log_2\frac{\text{largest starting height}}{\text{smallest simple-root height}} = O\big(n^4 \log(n(1+\beta))\big)', 32, MUTED)).arrange(
            DOWN, buff=0.3).move_to(UP * 0.2)
        self.play(FadeIn(r3[0]), Write(r3[1]), run_time=1.6)
        self.wait(2.5)
        self.play(FadeIn(r3[2]), run_time=0.8)
        self.wait(5.0)
        hr = VGroup(T('higher rank: a recursive version reduces everything', 26, PCOL),
                    T('to the numbers game of Mozes and Eriksson', 26, PCOL)).arrange(DOWN, buff=0.1).move_to(DOWN * 2.6)
        self.play(FadeIn(hr), run_time=0.7)
        self.until(end, extra=0.3)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)


class NumbersGame(Narrated):
    def construct(self):
        end = self.say('fast10')
        hdr = T('Conjecture UG (uniform growth)', 32, GOLD).to_edge(UP, buff=0.4)
        self.play(FadeIn(hdr), run_time=0.6)
        # three-node game with pairings -3
        npos = [np.array(p) for p in ([-5.0, 0.6, 0], [-3.4, 2.1, 0], [-1.8, 0.6, 0])]
        edges = VGroup(*[Line(npos[a], npos[b], color=WALL, stroke_width=3) for a, b in ((0, 1), (1, 2), (0, 2))])
        elab = VGroup(*[T('−3', 20, MUTED).move_to((npos[a] + npos[b]) / 2 + np.array([0, 0.22, 0])) for a, b in ((0, 1), (1, 2), (0, 2))])
        nodes = VGroup(*[Circle(radius=0.36, color=VCOL[i], stroke_width=3, fill_color=BG, fill_opacity=1).move_to(npos[i]) for i in range(3)])
        states = [((4, -1, -2), 30, None), ((-4, 11, 10), 26, 0), ((29, -11, 43), 15, 1)]
        vals = VGroup(*[Integer(states[0][0][i], font_size=30, color=INK).move_to(npos[i]) for i in range(3)])
        hlab = VGroup(T('height', 22, MUTED), Integer(30, font_size=30, color=GOLD)).arrange(RIGHT, buff=0.2).move_to([-3.4, -0.6, 0])
        rl = VGroup(T('fire i if pᵢ > 0 and the height stays > 0:', 20, MUTED),
                    M(r'y \mapsto y - p_i\alpha_i', 28)).arrange(DOWN, buff=0.08).move_to([-3.4, -1.5, 0])
        self.play(Create(edges), FadeIn(elab), FadeIn(nodes), FadeIn(vals), FadeIn(hlab), FadeIn(rl), run_time=1.2)
        for st, h, fired in states[1:]:
            self.play(Flash(npos[fired], color=GOLD, flash_radius=0.55), run_time=0.5)
            self.play(*[vals[i].animate.set_value(st[i]) for i in range(3)], hlab[1].animate.set_value(h), run_time=0.8)
        stop = T('no firing allowed: stop (2 firings)', 22, POS).move_to([-3.4, -2.3, 0])
        self.play(FadeIn(stop), run_time=0.5)
        # affine pair
        af = VGroup(T('affine pair (pairing −2), height 1,000,000:', 22, MUTED),
                    T('naive play:', 24)).arrange(DOWN, aligned_edge=LEFT, buff=0.15)
        panel(af, y=2.3)
        ctr = Integer(0, font_size=34, color=NEG).next_to(af[1], RIGHT, buff=0.25)
        fir = T('firings', 24).next_to(af[1], RIGHT, buff=1.45)
        self.play(FadeIn(af), FadeIn(ctr), FadeIn(fir), run_time=0.5)
        self.play(ctr.animate.set_value(1000), run_time=2.0, rate_func=linear)
        aj = panel(T('with a closed-form affine jump: 1 step', 24, GOLD), below=af, buff=0.2)
        self.play(FadeIn(aj), run_time=0.5)
        conj = VGroup(T('Conjecture: with affine jumps,', 26, GOLD),
                      M(r'\text{steps} \;\le\; q(r)\,(X+1) \quad\text{for a polynomial } q', 32)).arrange(DOWN, aligned_edge=LEFT, buff=0.12)
        panel(conj, below=aj, buff=0.5)
        self.play(FadeIn(conj), run_time=0.8)
        self.wait(4.0)
        st_ = VGroup(T('proved for r ≤ 2  ⇒  rank 3 is polynomial', 24, GOLD),
                     T('6000 random games: ≤ 6.33 × digits', 22, MUTED),
                     T('25,000 descents: ACCEL ≤ 124 macro-steps', 22, MUTED),
                     T('(plain descent: up to 12,277 moves)', 22, MUTED),
                     T('reduction not yet independently checked', 22, PCOL)).arrange(DOWN, aligned_edge=LEFT, buff=0.08)
        panel(st_, below=conj, buff=0.4)
        for kk, l in enumerate(st_):
            self.play(FadeIn(l), run_time=0.5)
            self.wait([3.0, 3.0, 2.0, 2.0, 1.0][kk])
        self.until(end, extra=0.3)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)


class FastCorrect(Narrated):
    def construct(self):
        end = self.say('fast11')
        hdr = T('Why the fast version is still correct', 32, GOLD).to_edge(UP, buff=0.4)
        self.play(FadeIn(hdr), run_time=0.6)
        items = [('macro-steps are compositions of ordinary moves', 'YES still has an exact receipt (Theorem A)'),
                 ('an obtuse basis = simple roots of the target chamber', 'ACCEL ends where the plain descent ends (Theorem M)'),
                 ('mutation-acyclic ⇒ the selected class passes', 'its receipt appears ⇒ a NO there is trustworthy'),
                 ('#macro-steps ≤ #moves ≤ the proven caps', 'UG only bounds the time; NO stays correct without it')]
        cards = VGroup()
        for a, b in items:
            tick = T('✓', 30, GOLD)
            txt = VGroup(T(a, 26), T(b, 22, MUTED)).arrange(DOWN, aligned_edge=LEFT, buff=0.08)
            cards.add(VGroup(tick, txt).arrange(RIGHT, buff=0.35, aligned_edge=UP))
        cards.arrange(DOWN, aligned_edge=LEFT, buff=0.42).move_to(DOWN * 0.2)
        for c, w in zip(cards, [4.5, 6.5, 7.0, 6.0]):
            self.play(FadeIn(c, shift=0.1 * RIGHT), run_time=0.7)
            self.wait(w)
        self.until(end)

        end = self.say('fast12')
        self.play(FadeOut(cards), run_time=0.5)
        bits = T('all numbers: polynomially many digits; receipt by repeated squaring', 24, MUTED).move_to(UP * 2.2)
        self.play(FadeIn(bits), run_time=0.7)
        self.wait(3.5)
        box = VGroup(T('Assuming Conjecture UG (and Theorem M for correctness):', 26, PCOL),
                     T('mutation-acyclicity is decidable in time polynomial', 30, GOLD),
                     M(r'\text{in } n \text{ and } \log\beta', 40, GOLD)).arrange(DOWN, buff=0.18)
        frame = SurroundingRectangle(box, buff=0.35, corner_radius=0.2, color=GOLD)
        VGroup(frame, box).move_to(UP * 0.2)
        self.play(Create(frame), FadeIn(box), run_time=1.0)
        self.wait(6.0)
        prac = T('in practice: triangle + tail, 18 vertices, ~100,000 classes  →  2.5 s', 24).move_to(DOWN * 2.4)
        self.play(FadeIn(prac), run_time=0.7)
        self.until(end, extra=0.3)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)
