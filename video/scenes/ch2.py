"""Chapter 2: the receipt."""
from common import *

TRI = [np.array(p) for p in ([-1.5, -1.0, 0], [0.0, 1.3, 0], [1.5, -1.0, 0])]


def framed(B):
    n = len(B); E = [[0] * (2 * n) for _ in range(2 * n)]
    for i in range(n):
        for j in range(n):
            E[i][j] = B[i][j]
        E[n + i][i] = 1; E[i][n + i] = -1
    return E


def cvec_matrix(E, n, size=30):
    cols = [[E[n + i][k] for i in range(n)] for k in range(n)]
    rows = [[cols[k][i] for k in range(n)] for i in range(n)]
    m = Matrix(rows, element_to_mobject_config=dict(font_size=size), h_buff=1.0)
    for k in range(n):
        col = cols[k]; sign = POS if all(x >= 0 for x in col) else NEG
        for i in range(n):
            m.get_entries()[i * n + k].set_color(sign)
    return m, cols


class CVectors(Narrated):
    def construct(self):
        Q0 = from_upper([2, 2, 2], 3)
        shift = LEFT * 2.8 + DOWN * 0.2
        pos = [p + shift for p in TRI] + [p + shift for p in
                                          (np.array([-2.9, -2.2, 0]), np.array([0, 2.75, 0]), np.array([2.9, -2.2, 0]))]
        labels = ['1', '2', '3', "1'", "2'", "3'"]
        lt = {(0, 3): 0.5, (1, 4): 0.5, (2, 5): 0.5}
        end = self.say('cvec1')
        E = framed(Q0)
        q = quiver_mob(Q0, pos[:3], wsize=26)
        self.play(FadeIn(q), run_time=1.0)
        q0l = panel(T('acyclic quiver  Q₀', 30), y=2.8)
        self.play(FadeIn(q0l), run_time=0.6)
        self.wait(1.2)
        qf = quiver_mob(E, pos, wsize=24, frozen=(3, 4, 5), labels=labels, label_t=lt)
        self.play(FadeIn(VGroup(*[qf.verts[i] for i in (3, 4, 5)])), run_time=0.8)
        fz = [qf.edges[k] for k in qf.edges if k[1] >= 3]
        self.play(*[GrowArrow(a) for a in fz], *[FadeIn(qf.weights[k]) for k in qf.edges if k[1] >= 3], run_time=1.0)
        self.remove(q); self.add(qf)
        fl = panel(T('frozen copies (never mutated)', 24, MUTED), below=q0l, buff=0.25)
        self.play(FadeIn(fl), run_time=0.6)
        self.wait(1.5)
        cur = qf; Ec = E; hist = VGroup()
        for idx, k in enumerate([1, 0]):
            En = mutate(Ec, k)
            nq = quiver_mob(En, pos, wsize=24, frozen=(3, 4, 5), labels=labels, label_t=lt)
            lab = M(r'\mu_%d' % (k + 1), 38, GOLD)
            if idx == 0:
                panel(lab, below=fl, buff=0.5)
            else:
                lab.next_to(hist[-1], RIGHT, buff=0.35)
            hist.add(lab)
            self.play(FadeIn(lab), *quiver_transition(cur, nq, k), run_time=1.6)
            self.remove(*cur.edges.values(), *cur.weights.values()); self.add(nq)
            cur, Ec = nq, En
            self.wait(1.0)
        self.until(end)

        end = self.say('cvec2')
        m, cols = cvec_matrix(Ec, 3, size=38)
        hdr = VGroup(*[M(r'c_%d' % (k + 1), 32, VCOL[k]) for k in range(3)])
        grp = VGroup(hdr, m)
        panel(m, below=hist, buff=0.8)
        for k in range(3):
            hdr[k].next_to(m.get_columns()[k], UP, buff=0.25)
        # tally vertex 3's arrows to the frozen copies, one entry at a time
        k0 = 2
        self.play(FadeIn(hdr), FadeIn(m.get_brackets()), run_time=0.6)
        ents = m.get_entries()
        for i in range(3):
            key = (k0, 3 + i)
            anims = [FadeIn(ents[i * 3 + k0], scale=1.4)]
            if key in cur.edges:
                anims += [Indicate(cur.edges[key], color=VCOL[k0], scale_factor=1.05),
                          Indicate(cur.weights[key], color=VCOL[k0], scale_factor=1.6)]
            self.play(*anims, run_time=0.9)
            self.wait(0.4)
        sgn = panel(T("arrow from i' into k counts +, out of k counts −", 22, MUTED), below=m, buff=0.25)
        self.play(FadeIn(sgn), run_time=0.5)
        self.play(*[FadeIn(ents[i * 3 + k]) for i in range(3) for k in range(3) if k != k0], run_time=0.8)
        self.wait(0.8)
        self.play(FadeOut(sgn), run_time=0.3)
        sc = panel(VGroup(T('sign-coherent:', 26), T('all ≥ 0', 26, POS), T('or all ≤ 0', 26, NEG)).arrange(
            RIGHT, buff=0.2), below=m, buff=0.5)
        self.play(FadeIn(sc), run_time=0.8)
        for k in range(3):
            self.play(Indicate(m.get_columns()[k], color=POS if all(x >= 0 for x in cols[k]) else NEG), run_time=0.7)
        self.wait(1.5)
        why = panel(VGroup(T('acyclic case (Speyer–Thomas):', 22, MUTED),
                           T('c-vector = ± a dimension vector', 24)).arrange(DOWN, aligned_edge=LEFT, buff=0.08), below=sc, buff=0.4)
        self.play(FadeIn(why), run_time=0.7)
        self.until(end, extra=0.3)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)


class SpeyerThomas(Narrated):
    def construct(self):
        end = self.say('st1')
        hdr = T('Speyer–Thomas: which vectors are c-vectors?', 34, INK).to_edge(UP, buff=0.45)
        self.play(FadeIn(hdr), run_time=0.8)
        ex_t = T('our example (from the last scene):', 22, MUTED)
        cvs = VGroup(M(r'c_1 = (-1,0,0)', 32, NEG), M(r'c_2 = (0,-1,0)', 32, NEG), M(r'c_3 = (6,2,1)', 32, POS)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.15)
        exg = VGroup(ex_t, cvs).arrange(DOWN, aligned_edge=LEFT, buff=0.2)
        panel(exg, y=2.0)
        self.play(FadeIn(exg), run_time=0.8)
        self.until(end)

        def card(num, title, formula, y):
            n_ = T(num, 34, GOLD)
            body = VGroup(T(title, 28), formula).arrange(DOWN, aligned_edge=LEFT, buff=0.15)
            g = VGroup(n_, body).arrange(RIGHT, buff=0.4, aligned_edge=UP)
            g.move_to([0, y, 0]).align_to([-6.6, 0, 0], LEFT)
            return g
        c1 = card('1', 'each vector is a real root of Q₀', M(r'e_i \xrightarrow{\text{reflections}} v', 34), 1.6)
        c2 = card('2', 'same sign  ⇒  pairing ≤ 0', M(r'(v_i, v_j) \le 0', 34), -0.1)
        c3 = card('3', 'positives first, then negatives:', M(r's_{v_1}\cdots s_{v_n} = s_1 s_2 \cdots s_n', 34), -1.8)

        end = self.say('st2')
        self.play(FadeIn(c1, shift=0.1 * RIGHT), run_time=0.8)
        self.wait(5.5)
        chain = VGroup(M('e_3', 32), M(r'\xrightarrow{s_2}', 32), M('(0,2,1)', 32), M(r'\xrightarrow{s_1}', 32),
                       M('(6,2,1)', 32, POS)).arrange(RIGHT, buff=0.15)
        panel(chain, below=exg, buff=0.5)
        self.play(LaggedStart(*[FadeIn(x) for x in chain], lag_ratio=0.3), run_time=1.6)
        self.until(end)

        end = self.say('st3')
        self.play(FadeIn(c2, shift=0.1 * RIGHT), run_time=0.8)
        self.wait(2.5)
        pr = panel(M(r'(c_1, c_2) = -2 \le 0\ \checkmark', 32, NEG), below=chain, buff=0.35)
        self.play(FadeIn(pr), run_time=0.7)
        self.until(end)

        end = self.say('st4')
        self.play(FadeIn(c3, shift=0.1 * RIGHT), run_time=0.8)
        cox = T('(the Coxeter element)', 22, MUTED).next_to(c3, DOWN, buff=0.1).align_to(c3[1], LEFT)
        self.play(FadeIn(cox), run_time=0.5)
        self.wait(6.0)
        od = panel(M(r's_{c_3}\, s_{c_1}\, s_{c_2} = s_1 s_2 s_3\ \checkmark', 32, POS), below=pr, buff=0.35)
        self.play(FadeIn(od), run_time=0.7)
        self.until(end)

        end = self.say('st5')
        self.play(FadeOut(VGroup(chain, pr, od, cox)), run_time=0.4)
        nz = VGroup(T('Nakanishi–Zelevinsky:', 28, MUTED), M(r'B_t = C^{\mathsf T} B_0\, C', 44, GOLD)).arrange(RIGHT, buff=0.4)
        nz.move_to(DOWN * 3.1)
        self.play(FadeIn(nz[0]), Write(nz[1]), run_time=1.6)
        cap = panel(VGroup(T('columns of C = the c-vectors', 24, MUTED), T('⇒ the exchange matrix of that seed', 24, MUTED)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.1), below=exg, buff=0.6)
        self.play(FadeIn(cap), run_time=0.6)
        self.until(end, extra=0.3)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)


class Receipt(Narrated):
    def construct(self):
        B = from_upper([0, 7, -110, -5, 79, -379], 4)
        B0 = from_upper([1, 2, 3, 0, 2, 1], 4)
        V = [[7, 1, 0, 2], [24, 0, 5, 5], [-5, 0, -1, -1], [0, -2, -1, -4]]
        PAPER = '#f3eee2'; DARK = '#22252e'
        end = self.say('rec1')
        # the slip
        w, h = 5.6, 7.3
        top = 3.65
        zig = [np.array([-w / 2 + i * w / 16, top - h - (0.12 if i % 2 else 0), 0]) for i in range(17)]
        pts = [np.array([-w / 2, top, 0]), np.array([w / 2, top, 0])] + zig[::-1]
        slip = Polygon(*pts, stroke_width=0, fill_color=PAPER, fill_opacity=1).shift(RIGHT * 3.4)
        ttl = Text('RECEIPT', font=FONT, font_size=32, color=DARK, weight=BOLD).move_to(slip.get_top() + DOWN * 0.45)
        dash = DashedLine(slip.get_left() + UP * 2.65, slip.get_right() + UP * 2.65, color=DARK, stroke_width=1.5)
        qpos = [np.array(p) * 0.4 + slip.get_center() + UP * 1.95 for p in
                ([-2.0, 1.0, 0], [2.0, 1.0, 0], [2.0, -1.0, 0], [-2.0, -1.0, 0])]
        q0 = quiver_mob(B0, qpos, r=0.17, wsize=16, sw=2.2, vcolors=[DARK] * 4)
        for v in q0.verts:
            v[0].set_fill(PAPER, opacity=1)
        for wl in q0.weights.values():
            wl.set_color(DARK)
        for e in q0.edges.values():
            e.set_color(DARK)
        lq = Text('acyclic Q₀', font=FONT, font_size=20, color=DARK).next_to(q0, LEFT, buff=0.15)
        mat = Matrix(V, element_to_mobject_config=dict(font_size=26), h_buff=0.8, v_buff=0.55)
        mat.set_color(DARK)
        for i in range(4):
            for j in range(4):
                mat.get_entries()[4 * i + j].set_color('#178f80' if i < 2 else '#c4473a')
        mlab = MathTex('C^{\\mathsf T} =', font_size=30, color=DARK)
        mg = VGroup(mlab, mat).arrange(RIGHT, buff=0.2).move_to(slip.get_center() + DOWN * 0.25)
        checks = VGroup(*[Text(s, font=FONT, font_size=20, color=DARK) for s in
                          ('1  real roots', '2  same-sign pairings ≤ 0', '3  reflection product = Coxeter',
                           'Cᵀ B₀ C  =  B (reordered)')]).arrange(DOWN, aligned_edge=LEFT, buff=0.16)
        checks.next_to(mg, DOWN, buff=0.35).align_to(slip, LEFT).shift(RIGHT * 0.5)
        self.play(FadeIn(slip, shift=0.4 * DOWN), FadeIn(ttl), Create(dash), run_time=1.0)
        self.play(FadeIn(q0), FadeIn(lq), run_time=0.8)
        self.play(FadeIn(mg), run_time=0.8)
        self.play(FadeIn(checks), run_time=0.6)
        bq = quiver_mob(B, [np.array(p) * 0.5 + LEFT * 3.6 + UP * 1.6 for p in
                            ([-2.0, 1.7, 0], [2.0, 1.7, 0], [2.0, -1.7, 0], [-2.0, -1.7, 0])], r=0.24, wsize=20,
                        label_t={(0, 2): 0.3, (1, 3): 0.3})
        bl = T('your quiver B', 26, MUTED).next_to(bq, UP, buff=0.3)
        self.play(FadeIn(bq), FadeIn(bl), run_time=0.8)
        ticks = VGroup()
        for c in checks:
            tk = Text('✓', font=FONT, font_size=26, color='#178f80').next_to(c, RIGHT, buff=0.2)
            ticks.add(tk)
        for tk in ticks:
            self.play(FadeIn(tk, scale=1.5), run_time=0.5)
            self.wait(0.6)
        eq = T('⇒  B is mutation-equivalent to Q₀', 26, GOLD).move_to([-3.6, -0.6, 0])
        self.play(FadeIn(eq), run_time=0.8)
        self.until(end)

        end = self.say('rec2')
        note = VGroup(T('integer arithmetic only', 26), T('no search, no trust', 26, MUTED)).arrange(
            DOWN, buff=0.12).move_to([-3.6, -1.5, 0])
        self.play(FadeIn(note), run_time=0.8)
        self.wait(3.5)
        sound = badge('Every YES is correct  (soundness)', GOLD, 26).move_to([-3.6, -2.7, 0])
        self.play(FadeIn(sound, scale=1.1), run_time=0.8)
        self.until(end)

        end = self.say('rec3')
        self.play(FadeOut(VGroup(note, eq)), run_time=0.5)
        hard = VGroup(T('But how do we find C?', 32, GOLD), T('search space: every integer matrix', 24, MUTED)).arrange(
            DOWN, buff=0.15).move_to([-3.6, -1.1, 0])
        self.play(FadeIn(hard), run_time=0.8)
        self.until(end, extra=0.3)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)
