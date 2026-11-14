"""Chapter 5 (halting) and chapter 6 (status, recap, end card)."""
from common import *


class Halt(Narrated):
    def construct(self):
        end = self.say('halt1')
        ttl = T('It always halts, with YES or NO', 36, GOLD).to_edge(UP, buff=0.45)
        self.play(FadeIn(ttl), run_time=0.8)
        worry = VGroup(T('the worry: at non-seed orders,', 28), T('could the descent run forever?', 28, NEG)).arrange(
            DOWN, buff=0.15).move_to(UP * 1.3)
        loop = Arc(radius=0.55, start_angle=0.3, angle=5.6, color=NEG, stroke_width=4).add_tip(tip_length=0.2)
        loop.next_to(worry, RIGHT, buff=0.6)
        self.play(FadeIn(worry), Create(loop), run_time=1.2)
        self.play(Rotate(loop, -2 * PI, about_point=loop.get_center()), run_time=2.0)
        self.wait(2.5)
        fix = badge('bounded version: every loop gets a limit computable from B', INK, 26).move_to(DOWN * 0.2)
        self.play(FadeIn(fix, shift=0.2 * UP), FadeOut(loop), run_time=0.8)
        self.until(end)

        end = self.say('halt2')
        self.play(FadeOut(VGroup(worry, fix)), run_time=0.5)
        rows = []

        def row(name, why, y):
            a = T(name, 26, GOLD); b = why
            g = VGroup(a, b).arrange(RIGHT, buff=0.5)
            a.move_to([-4.3, y, 0]).align_to([-6.3, 0, 0], LEFT)
            b.next_to(a, RIGHT, buff=0.4).align_to([-2.4, 0, 0], LEFT)
            return VGroup(a, b)
        r1 = row('orderings', M(r'n!', 36), 2.45)
        r2 = row('candidate quivers', VGroup(M(r'\textstyle\sum b_{ij}^2 \;\le\; n + \operatorname{tr} c', 34),
                                             T('⇒ finitely many', 24, MUTED)).arrange(RIGHT, buff=0.3), 1.7)
        der = M(r'U = I - N,\quad U^{-1} = \textstyle\sum_k N^k \ge 0,\quad (U^{-1})_{ij} \ge b_{ij}', 28, MUTED)
        der.move_to([0, 1.1, 0]).align_to([-2.4, 0, 0], LEFT)
        r3 = row('target points', VGroup(M(r'2n+1', 34), T('n+1 of them safely off the walls', 24, MUTED)).arrange(
            RIGHT, buff=0.3), 0.4)
        self.play(FadeIn(r1, shift=0.15 * RIGHT), run_time=0.7)
        self.wait(2.5)
        self.play(FadeIn(r2, shift=0.15 * RIGHT), run_time=0.7)
        self.wait(5.0)
        self.play(FadeIn(der), run_time=0.8)
        self.wait(9.0)
        self.play(FadeIn(r3, shift=0.15 * RIGHT), run_time=0.7)
        self.until(end)

        end = self.say('halt3')
        r4 = row('descent steps', VGroup(T('simple-root heights ≥ h* > 0', 24),
                                          T('(Liouville: a nonzero algebraic integer times its', 20, MUTED),
                                          T(' conjugates is a nonzero integer)', 20, MUTED),
                                          T('⇒ finitely many roots below the start', 24, MUTED)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.06), -0.75)
        self.play(FadeIn(r4, shift=0.15 * RIGHT), run_time=0.7)
        # small lattice picture: roots k1*pi1 + k2*pi2 below a height line
        O = np.array([4.95, -3.8, 0]); p1 = np.array([0.3, 0.06, 0]); p2 = np.array([0.05, 0.28, 0])
        pts = VGroup()
        for k1 in range(0, 6):
            for k2 in range(0, 6):
                if k1 + k2 == 0:
                    continue
                pos = O + k1 * p1 + k2 * p2
                h = 1.0 * k1 + 1.3 * k2
                pts.add(Dot(pos, radius=0.045, color=GOLD if h <= 4.2 else MUTED))
        hl = DashedLine(O + 4.2 * p1 + 0.0 * p2 + np.array([0.3, -0.1, 0]), O + 0 * p1 + 3.23 * p2 + np.array([-0.3, 0.1, 0]),
                        color=GOLD, stroke_width=2)
        hll = T('start height', 18, GOLD).next_to(hl.get_end(), LEFT, buff=0.1)
        self.play(FadeIn(pts), Create(hl), FadeIn(hll), run_time=1.2)
        self.wait(7.5)
        r5 = row('walk along axis', VGroup(T('≤ n+1 chambers', 24), T('(n walls per period)', 22, MUTED)).arrange(RIGHT, buff=0.25), -1.85)
        self.play(FadeIn(r5, shift=0.15 * RIGHT), run_time=0.7)
        self.wait(4.0)
        r6 = row('powers of c', VGroup(T('signs freeze beyond m*', 24), T('⇒ |m| ≤ m*', 24, MUTED)).arrange(RIGHT, buff=0.25), -2.6)
        self.play(FadeIn(r6, shift=0.15 * RIGHT), run_time=0.7)
        self.until(end)

        end = self.say('halt4q')
        allrows = VGroup(r1, r2, der, r3, r4, r5, r6, pts, hl, hll)
        self.play(FadeOut(allrows), run_time=0.5)
        k4 = VGroup(T('limits proved big enough only at the seed order', 28),
                    T('So why is giving up elsewhere safe?', 30, GOLD)).arrange(DOWN, buff=0.3).move_to(UP * 0.8)
        self.play(FadeIn(k4[0]), run_time=0.7)
        self.wait(3.5)
        self.play(FadeIn(k4[1]), run_time=0.7)
        self.until(end)
        self.pause_card(self.beats['halt4q']['pause'], where=[0, -1.4, 0])
        self.play(FadeOut(k4), run_time=0.4)

        end = self.say('halt4')
        left = VGroup(T('a YES never uses the limits', 28, GOLD), T('receipts are checked exactly,', 24), T('however they were found', 24)).arrange(DOWN, buff=0.15)
        right = VGroup(T('at the seed order', 28, GOLD), T('the limits are big enough', 24), T('⇒ the receipt is found', 24, GOLD)).arrange(DOWN, buff=0.15)
        boxes = VGroup()
        for g, col in ((left, GOLD), (right, WALL)):
            boxes.add(SurroundingRectangle(g, buff=0.3, corner_radius=0.15, color=col))
        VGroup(VGroup(boxes[0], left), VGroup(boxes[1], right)).arrange(RIGHT, buff=0.8).move_to(UP * 1.0)
        left.move_to(boxes[0]); right.move_to(boxes[1])
        self.play(Create(boxes[0]), FadeIn(left), run_time=0.9)
        self.wait(4.0)
        self.play(Create(boxes[1]), FadeIn(right), run_time=0.9)
        self.wait(4.0)
        out = VGroup(VGroup(T('some ordering gives a receipt', 26), T('→  YES', 30, POS)).arrange(RIGHT, buff=0.3),
                     VGroup(T('no ordering does', 26), T('→  NO', 30, NEG)).arrange(RIGHT, buff=0.3),
                     T('never "unknown"', 28, GOLD)).arrange(DOWN, buff=0.25).move_to(DOWN * 2.0)
        for o in out:
            self.play(FadeIn(o, shift=0.15 * UP), run_time=0.6)
            self.wait(1.4)
        self.until(end)

        end = self.say('halt5')
        self.play(FadeOut(VGroup(boxes, left, right, out)), run_time=0.5)
        fml = VGroup(M(r'T(B) \;\le\; \big(n(1+\beta)\big)^{8n^5}', 56, GOLD),
                     M(r'\beta = \max |b_{ij}|', 32, MUTED)).arrange(DOWN, buff=0.25).move_to(UP * 1.2)
        self.play(Write(fml[0]), run_time=2.0)
        self.play(FadeIn(fml[1]), run_time=0.6)
        self.wait(2.5)
        ex = VGroup(M(r'n = 3,\ \beta = 1:\quad \approx 10^{1513}', 40), T('astronomical, but finite  ⇒  decidable', 28, GOLD)).arrange(
            DOWN, buff=0.25).next_to(fml, DOWN, buff=0.6)
        self.play(FadeIn(ex[0]), run_time=0.8)
        self.wait(3.0)
        self.play(FadeIn(ex[1]), run_time=0.8)
        self.wait(3.5)
        prac = VGroup(T('exact arithmetic, no floating point', 24, MUTED), T('the hook quiver: about one second', 26)).arrange(
            DOWN, buff=0.12).next_to(ex, DOWN, buff=0.5)
        self.play(FadeIn(prac), run_time=0.8)
        self.until(end, extra=0.3)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)


class Status(Narrated):
    def construct(self):
        end = self.say('stat1')
        ttl = T('Status: what is proved, and what is not', 34).to_edge(UP, buff=0.4)
        self.play(FadeIn(ttl), run_time=0.7)
        data = [(['A YES is always correct'], ['proved, using Speyer–Thomas', 'and Nakanishi–Zelevinsky'], GOLD, 2.6),
                (['Theorem M'], ['two proofs: derived category (audited),', 'elementary flows (new); not refereed'], PCOL, 9.0),
                (['ρ strictly dominant'], ['traced to the literature;', 'one source not checked'], QCOL, 5.5),
                (['lemma behind the fast variant'], ['now proved (Fu–Keller)'], GOLD, 2.5),
                (['decidability'], ['proved, given Theorem M'], GOLD, 2.5),
                (['Theorem P, Selection'], ['proved (Selection without Theorem M)'], GOLD, 4.5),
                (['polynomial time'], ['rank 3: proved; general n:', 'assuming Conjecture UG'], PCOL, 5.5),
                (['tests, ranks 3 to 10'], ['agree with independent checks', 'on tens of thousands of quivers'], QCOL, 4.0)]
        rows = VGroup(); DY = 0.76
        y = 2.65
        for claim, status, col, w in data:
            c = VGroup(*[T(s_, 23, INK) for s_ in claim]).arrange(DOWN, aligned_edge=LEFT, buff=0.04)
            dot = Dot(radius=0.09, color=col)
            st = VGroup(*[T(s_, 21, col) for s_ in status]).arrange(DOWN, aligned_edge=LEFT, buff=0.04)
            c.move_to([0, y, 0]).align_to([-6.4, 0, 0], LEFT)
            dot.move_to([-0.5, y, 0])
            st.move_to([0, y, 0]).align_to([-0.15, 0, 0], LEFT)
            rows.add(VGroup(c, dot, st)); y -= DY
        lines = VGroup(*[Line([-6.4, 2.65 - DY * k + DY / 2, 0], [6.6, 2.65 - DY * k + DY / 2, 0], color=WALL,
                              stroke_width=1, stroke_opacity=0.5) for k in range(1, 8)])
        self.play(FadeIn(lines), run_time=0.5)
        for r, (_, _, _, w) in zip(rows, data):
            self.play(FadeIn(r, shift=0.1 * RIGHT), run_time=0.6)
            self.wait(w)
        self.until(end, extra=0.3)

        end = self.say('stat2')
        self.play(FadeOut(VGroup(rows, lines)), run_time=0.5)
        sub = T('Outside ingredients, taken on trust', 30, GOLD).next_to(ttl, DOWN, buff=0.45)
        groups = [('main line', ['Speyer–Thomas: c-vectors', 'Nakanishi–Zelevinsky formula', 'Coxeter spectral facts',
                                 'Dyer–Deodhar', 'Baumeister–Dyer–Stump–Wegener', 'Felikson–Shapiro–Tumarkin'], INK, 'For the main line'),
                  ('fast version adds', ['Fu–Keller: cluster categories', 'Neville; Fomin–Neville'], QCOL, 'The fast version adds'),
                  ('appendix proof only', ['derived category, Serre duality', 'Kac; de la Peña–Takane'], MUTED, 'The appendix proof uses')]
        cols = VGroup()
        for head, items, col, cue in groups:
            cols.add(VGroup(T(head, 24, GOLD), *[T('• ' + n_, 22, col) for n_ in items]).arrange(DOWN, aligned_edge=LEFT, buff=0.16))
        cols.arrange(RIGHT, buff=0.7, aligned_edge=UP).next_to(sub, DOWN, buff=0.45)
        if cols.width > 13.2:
            cols.scale_to_fit_width(13.2)
        self.play(FadeIn(sub), run_time=0.6)
        for c_, (_, _, _, cue) in zip(cols, groups):
            self.at('stat2', cue)
            self.play(LaggedStart(*[FadeIn(x) for x in c_], lag_ratio=0.3), run_time=2.0)
        grid = cols
        newi = T('new ingredients (Theorem M, …): proved in the notes, with the caveats above', 24, PCOL).to_edge(DOWN, buff=0.6)
        self.at('stat2', 'but the main line')
        self.play(FadeIn(newi), run_time=0.7)
        self.until(end, extra=0.3)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)


class Recap(Narrated):
    def construct(self):
        end = self.say('recap1')
        ttl = T('Recap', 40, GOLD).to_edge(UP, buff=0.45)
        self.play(FadeIn(ttl), run_time=0.6)
        pts = VGroup(
            T('1.  The companion U(B) is an acyclic Euler form in disguise.', 26),
            T('2.  The Coxeter element points the way, along its axis.', 26),
            T('3.  Descent toward the axis lands in a slice (Theorem M).', 26),
            T('4.  The slice gives a receipt anyone can check:  every YES is right.', 26),
            T('5.  At the seed order the receipt is always found:  every NO is right.', 26),
            T('6.  Every loop has a computable limit:  it always ends with YES or NO.', 26),
            T('7.  Theorem P + Perron rule + ACCEL:  polynomial time, assuming Conjecture UG.', 26, PCOL),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.28).move_to(DOWN * 0.2)
        waits = [3.2, 3.0, 3.8, 4.5, 4.0, 3.5, 3.0]
        for p, w in zip(pts, waits):
            self.play(FadeIn(p, shift=0.12 * RIGHT), run_time=0.6)
            self.wait(w)
        self.until(end)

        end = self.say('recap2')
        self.play(FadeOut(pts), FadeOut(ttl), run_time=0.5)
        SQ = [np.array(p) for p in ([-2.0, 1.7, 0], [2.0, 1.7, 0], [2.0, -1.7, 0], [-2.0, -1.7, 0])]
        lt = {(0, 2): 0.3, (1, 3): 0.3}
        Q = from_upper([1, 2, -2, 0, -2, 2], 4); Qp = from_upper([-1, 2, 0, 0, -2, -2], 4)
        qa = quiver_mob(Q, [p * 0.62 + LEFT * 3.9 + UP * 1.4 for p in SQ], r=0.24, wsize=22, label_t=lt)
        qb = quiver_mob(Qp, [p * 0.62 + RIGHT * 3.9 + UP * 1.4 for p in SQ], r=0.24, wsize=22, label_t=lt)
        self.play(FadeIn(qa), FadeIn(qb), run_time=0.8)
        yes = T('YES', 40, POS).next_to(qb, DOWN, buff=0.4)
        self.play(FadeIn(yes, scale=1.3), run_time=0.6)
        self.wait(1.5)
        grid = VGroup(*[T('✗', 26, NEG) for _ in range(24)]).arrange_in_grid(rows=3, cols=8, buff=0.18)
        grid.next_to(qa, DOWN, buff=0.35)
        gl = T('24 orderings, no receipt', 22, MUTED).next_to(grid, DOWN, buff=0.15)
        self.play(LaggedStart(*[FadeIn(g, scale=1.4) for g in grid], lag_ratio=0.06), FadeIn(gl), run_time=2.2)
        no = T('NO', 40, NEG).next_to(gl, DOWN, buff=0.2)
        self.play(FadeIn(no, scale=1.3), run_time=0.6)
        trust = T('and now we know why that NO can be trusted', 28, GOLD).to_edge(DOWN, buff=0.35)
        self.play(FadeIn(trust), run_time=0.8)
        self.until(end, extra=0.5)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.7)


class EndCard(Narrated):
    def construct(self):
        t = T('Is this quiver secretly acyclic?', 46, INK)
        s = T('Now you can find out.', 36, GOLD).next_to(t, DOWN, buff=0.35)
        src = VGroup(T('Based on the draft notes', 22, MUTED),
                     T('"Deciding mutation-acyclicity of quivers via the Coxeter axis" (November 2026)', 22, MUTED)).arrange(
            DOWN, buff=0.1).to_edge(DOWN, buff=0.6)
        self.play(FadeIn(t, shift=0.2 * UP), run_time=1.0)
        self.play(FadeIn(s), run_time=0.8)
        self.play(FadeIn(src), run_time=0.8)
        self.wait(4.0)
        self.play(FadeOut(VGroup(t, s, src)), run_time=1.0)
