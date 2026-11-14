"""Chapter 4, elementary proof of Theorem M (arrow form) by flows, and the axis point in the slice's chamber."""
from common import *
from ch4 import strip_nodes, RHO, YP, YM

FD = json.load(open(os.path.join(DATA, 'flow.json')))
TRI = FD['tri']
FWD, BWD = QCOL, PCOL          # forward flow (along the arrow) and backward flow


def tri_pos(center, s=1.0):
    return [np.array(center, float) + s * np.array(p) for p in ([-1.7, -1.1, 0], [0, 1.5, 0], [1.7, -1.1, 0])]


def flow_pair(P, Q, r=0.32, off=0.13, w1=3.0, w2=3.0):
    """two parallel arrows between points P and Q: forward P->Q (offset left) and backward Q->P (offset right)."""
    P, Q = np.array(P, float), np.array(Q, float)
    d = (Q - P) / np.linalg.norm(Q - P); nrm = np.array([-d[1], d[0], 0])
    f = Arrow(P + nrm * off, Q + nrm * off, buff=r, stroke_width=w1, tip_length=0.18, color=FWD,
              max_tip_length_to_length_ratio=0.15, max_stroke_width_to_length_ratio=30)
    b = Arrow(Q - nrm * off, P - nrm * off, buff=r, stroke_width=w2, tip_length=0.18, color=BWD,
              max_tip_length_to_length_ratio=0.15, max_stroke_width_to_length_ratio=30)
    return f, b, nrm


def vert(p, i, r=0.3, size=26):
    c = Circle(radius=r, color=VCOL[i], stroke_width=3, fill_color=BG, fill_opacity=1).move_to(p)
    return VGroup(c, T(str(i + 1), size, VCOL[i]).move_to(p))


def numline(x0, x1, y, ticks):
    ln = Line([x0, y, 0], [x1, y, 0], color=WALL, stroke_width=3)
    marks = VGroup()
    for v, lab, col in ticks:
        x = x0 + (x1 - x0) * v / 2
        marks.add(VGroup(Line([x, y - 0.12, 0], [x, y + 0.12, 0], color=col, stroke_width=4),
                         M(lab, 24, col).next_to([x, y, 0], DOWN, buff=0.2)))
    return VGroup(ln, marks)


class FlowSteps(Narrated):
    def construct(self):
        end = self.say('fl1')
        ttl = T('Steps', 34, GOLD).to_edge(UP, buff=0.4)
        pos = tri_pos([-3.6, -0.2, 0], 1.15)
        q = quiver_mob(from_upper([2, 2, 2], 3), pos, r=0.3, wsize=24, sw=3)
        self.play(FadeIn(ttl), FadeIn(q), run_time=0.8)
        dfn = panel(VGroup(M(r'\text{step}(i \to j) \;=\; \log_\rho \frac{r_j}{r_i}', 38),
                           M(r'\text{Theorem M} \iff 0 < \text{step} < 2', 34, GOLD)).arrange(DOWN, aligned_edge=LEFT, buff=0.3), y=2.0)
        self.play(Write(dfn[0]), run_time=1.2)
        self.at('fl1', 'Theorem M says')
        self.play(FadeIn(dfn[1]), run_time=0.7)
        self.at('fl1', 'For a tree')
        tree = panel(T('tree: every step is exactly 1', 24, MUTED), below=dfn, buff=0.35)
        self.play(FadeIn(tree), run_time=0.6)
        self.at('fl1', 'In our example')
        st = TRI['steps']
        labs = VGroup()
        for (i, j), txt in [((0, 1), '2/3'), ((1, 2), '2/3'), ((0, 2), '4/3')]:
            mid = (pos[i] + pos[j]) / 2
            out = mid - np.array([-3.6, -0.2, 0]); out = out / np.linalg.norm(out)
            labs.add(VGroup(T('step', 18, GOLD), M(txt, 30, GOLD)).arrange(DOWN, buff=0.04).move_to(mid + 1.2 * out))
        self.play(LaggedStart(*[FadeIn(l, scale=1.2) for l in labs], lag_ratio=0.3), run_time=1.2)
        nl = numline(PANEL_X + 0.3, PANEL_X + 4.8, -1.4, [(0, '0', INK), (2, '2', INK), (st['12'], r'\tfrac23', GOLD),
                                                         (st['13'], r'\tfrac43', GOLD)])
        self.play(Create(nl[0]), FadeIn(nl[1]), run_time=0.8)
        self.at('fl1', 'Steps around a cycle')
        add = panel(M(r'\tfrac23 + \tfrac23 = \tfrac43', 34), y=-2.7)
        self.play(FadeIn(add), run_time=0.6)
        self.until(end)

        end = self.say('fl2')
        self.play(FadeOut(VGroup(q, labs, add, tree)), run_time=0.5)
        sq = [np.array(p) for p in ([-5.2, -1.6, 0], [-5.2, 1.4, 0], [-2.2, 1.4, 0], [-2.2, -1.6, 0])]
        B4 = from_upper([30, 0, 1, 30, 0, 30], 4)
        q4 = quiver_mob(B4, sq, vcolors=VCOL, r=0.28, wsize=22, sw=3)
        self.play(FadeIn(q4), run_time=0.8)
        s4 = FD['square']['steps']
        lab4 = VGroup(M('%.2f' % s4['12'], 28, GOLD).next_to((sq[0] + sq[1]) / 2, LEFT, buff=0.55),
                      M('%.2f' % s4['23'], 28, GOLD).next_to((sq[1] + sq[2]) / 2, UP, buff=0.45),
                      M('%.2f' % s4['34'], 28, GOLD).next_to((sq[2] + sq[3]) / 2, RIGHT, buff=0.55),
                      M('%.2f' % s4['14'], 30, NEG).next_to((sq[0] + sq[3]) / 2, DOWN, buff=0.45))
        self.at('fl2', 'The heavy arrows')
        self.play(FadeIn(lab4[:3]), run_time=0.8)
        self.at('fl2', 'and the single arrow')
        self.play(FadeIn(lab4[3], scale=1.3), run_time=0.7)
        nl2 = numline(PANEL_X + 0.3, PANEL_X + 4.8, -2.6, [(0, '0', INK), (2, '2', INK), (s4['12'], r'0.66', GOLD),
                                                          (s4['14'], r'1.99', NEG)])
        nl2[1][3][1].shift(UP * 0.85)
        self.play(FadeOut(nl), FadeIn(nl2), run_time=0.8)
        self.at('fl2', 'So the proof')
        tight = panel(T('no room to spare: the proof must be exact', 24, NEG), y=-3.5)
        self.play(FadeIn(tight), run_time=0.6)
        self.until(end, extra=0.3)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)


class FlowConserve(Narrated):
    def construct(self):
        end = self.say('fl3')
        ttl = T('Turn the eigenvectors into a flow', 32, GOLD).to_edge(UP, buff=0.4)
        C0 = np.array([-3.4, -0.5, 0]); pos = tri_pos(C0, 1.35)
        vs = VGroup(*[vert(pos[i], i) for i in range(3)])
        self.play(FadeIn(ttl), FadeIn(vs), run_time=0.8)
        defs = panel(VGroup(M(r'a = y^+ \ (\rho), \qquad c = y^- \ (1/\rho)', 30),
                            M(r'\text{forward along } k \to l:\quad F = \rho\, b\, c_k\, a_l', 30, FWD),
                            M(r'\text{backward}:\quad G = b\, a_k\, c_l', 30, BWD)).arrange(DOWN, aligned_edge=LEFT, buff=0.22), y=2.1)
        self.play(FadeIn(defs[0]), run_time=0.7)
        self.at('fl3', 'Along each arrow')
        pairs = {}
        for (i, j) in [(0, 1), (0, 2), (1, 2)]:
            f, b, nrm = flow_pair(pos[i], pos[j])
            pairs[(i, j)] = (f, b, nrm)
        self.play(*[GrowArrow(p[0]) for p in pairs.values()], FadeIn(defs[1]), run_time=1.0)
        self.at('fl3', 'and a backward flow')
        self.play(*[GrowArrow(p[1]) for p in pairs.values()], FadeIn(defs[2]), run_time=1.0)
        self.at('fl3', 'The total flowing out')
        cons = panel(VGroup(M(r'\text{out of } k = c_k\,(\rho+1)\,a_k', 30), T('(eigenvector equation for a)', 20, MUTED),
                            M(r'\text{into } k = a_k\,(\rho+1)\,c_k', 30), T('(eigenvector equation for c)', 20, MUTED)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.12), below=defs, buff=0.4)
        self.play(FadeIn(cons[:2]), run_time=0.7)
        self.at('fl3', 'and the total flowing in')
        self.play(FadeIn(cons[2:]), run_time=0.7)
        self.at('fl3', 'So flow is conserved')
        cb = panel(badge('flow is conserved at every vertex', GOLD, 24), below=cons, buff=0.35)
        self.play(FadeIn(cb), run_time=0.6)
        self.at('fl3', 'In our example')
        hund = VGroup(*[T('100', 22, INK).next_to(pos[i], d, buff=0.4) for i, d in zip(range(3), (DOWN + LEFT, UP, DOWN + RIGHT))])
        self.play(FadeIn(hund), run_time=0.7)
        self.until(end)

        end = self.say('fl4')
        self.play(FadeOut(VGroup(cons, cb, defs)), run_time=0.5)
        ratio = panel(M(r'\frac{G}{F} \;=\; \rho^{\,\text{step} - 1}', 44), y=2.0)
        self.play(Write(ratio), run_time=1.2)
        table = panel(VGroup(M(r'\text{step } 1:\ \ G = F \ \ \text{(balanced)}', 30),
                             M(r'\text{step } 2:\ \ G = \rho\,F', 30), M(r'\text{step } 0:\ \ F = \rho\,G', 30)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.18), below=ratio, buff=0.45)
        self.at('fl4', 'A step of one')
        self.play(FadeIn(table[0]), run_time=0.6)
        self.at('fl4', 'A step of two')
        self.play(FadeIn(table[1]), run_time=0.6)
        self.play(FadeIn(table[2]), run_time=0.6)
        self.at('fl4', 'So Theorem M says')
        tm = panel(VGroup(T('Theorem M:', 26, GOLD), T('no arrow is lopsided by a factor ρ', 26, GOLD)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.1), below=table, buff=0.45)
        self.play(FadeIn(tm), run_time=0.7)
        self.until(end)

        end = self.say('fl4q')
        self.play(FadeOut(VGroup(table, tm)), run_time=0.4)
        f13, b13, nrm = pairs[(0, 2)]
        hl = SurroundingRectangle(VGroup(f13, b13), color=GOLD, buff=0.12, corner_radius=0.1)
        qq = panel(VGroup(T('direct arrow 1 → 3: step 4/3', 26), T('Which flow is bigger, and by how much?', 26, GOLD)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.15), below=ratio, buff=0.5)
        self.play(Create(hl), FadeIn(qq), run_time=0.8)
        self.until(end)
        self.pause_card(self.beats['fl4q']['pause'], where=[PANEL_X + 2.1, -2.2, 0])

        end = self.say('fl4a')
        anims = []; nums = VGroup()
        for (i, j), (f, b, nrm) in pairs.items():
            key = '%d%d' % (i + 1, j + 1)
            Fv, Gv = TRI['F'][key], TRI['G'][key]
            f2, b2, _ = flow_pair(pos[i], pos[j], w1=1.2 + Fv / 12, w2=1.2 + Gv / 12)
            anims += [Transform(f, f2), Transform(b, b2)]
            mid = (pos[i] + pos[j]) / 2
            nums.add(T('%.1f' % Fv, 20, FWD).move_to(mid + nrm * 0.48), T('%.1f' % Gv, 20, BWD).move_to(mid - nrm * 0.48))
        ans = panel(VGroup(M(r'G = 72.4,\quad F = 27.6', 32, BWD), M(r'G/F = \rho^{1/3} \approx 2.62', 32)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.15), below=qq, buff=0.4)
        self.play(*anims, FadeIn(nums), run_time=1.2)
        self.play(FadeIn(ans), run_time=0.7)
        self.at('fl4a', 'The two short arrows')
        cen = sum(pos) / 3
        circ = Arc(radius=0.42, start_angle=math.radians(120), angle=-math.radians(300), color=GOLD, stroke_width=3).move_arc_center_to(cen)
        circ.add_tip(tip_length=0.15)
        circ = VGroup(circ, T('net flow', 18, GOLD).move_to(cen))
        self.play(Create(circ), run_time=1.0)
        self.until(end, extra=0.3)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)


class FlowExtremal(Narrated):
    def construct(self):
        end = self.say('fl5')
        ttl = T('The proof', 34, GOLD).to_edge(UP, buff=0.4)
        Pi, Pj = np.array([-4.6, 0.6, 0]), np.array([-2.0, 0.6, 0])
        vi = VGroup(Circle(radius=0.32, color=VCOL[0], stroke_width=3, fill_color=BG, fill_opacity=1).move_to(Pi), M('i', 30, VCOL[0]).move_to(Pi))
        vj = VGroup(Circle(radius=0.32, color=VCOL[2], stroke_width=3, fill_color=BG, fill_opacity=1).move_to(Pj), M('j', 30, VCOL[2]).move_to(Pj))
        f0, b0, nrm = flow_pair(Pi, Pj, r=0.36, off=0.14, w1=2.0, w2=7.0)
        F0l = M('F_0', 28, FWD).next_to(f0, UP, buff=0.12)
        G0l = M(r'G_0 = \rho^{D} F_0', 28, BWD).next_to(b0, DOWN, buff=0.12)
        self.play(FadeIn(ttl), FadeIn(vi), FadeIn(vj), run_time=0.8)
        dD = panel(M(r'D = \max_{\text{arrows}} |\,\text{step} - 1\,| \;>\; 0', 34), y=2.5)
        self.play(Write(dD), run_time=1.2)
        self.at('fl5', 'Take an arrow')
        self.play(GrowArrow(f0), GrowArrow(b0), FadeIn(F0l), FadeIn(G0l), run_time=1.0)
        # other edges at i and j
        others = VGroup()
        for ang in (140, 180, 220):
            th = math.radians(ang); Q = Pi + 1.4 * np.array([math.cos(th), math.sin(th), 0])
            others.add(Line(Pi, Q, color=WALL, stroke_width=2.5).set_opacity(0.8), Dot(Q, radius=0.08, color=MUTED))
        for ang in (40, 0, -40):
            th = math.radians(ang); Q = Pj + 1.2 * np.array([math.cos(th), math.sin(th), 0])
            others.add(Line(Pj, Q, color=WALL, stroke_width=2.5).set_opacity(0.8), Dot(Q, radius=0.08, color=MUTED))
        self.play(FadeIn(others), run_time=0.6)
        self.bring_to_front(vi, vj)
        self.until(end)

        end = self.say('fl6')
        steps = VGroup(T('at vertex i:', 24, VCOL[0]),
                       M(r'\text{surplus } G_0 - F_0 \text{ leaves along the other edges}', 28),
                       M(r'\text{each other edge: in} \;\ge\; \rho^{-D}\cdot\text{out}', 28),
                       M(r'\Rightarrow\ \text{their inflow} \;\ge\; \frac{G_0 - F_0}{\rho^{D} - 1}', 28),
                       M(r'\Rightarrow\ \text{through } i \;\ge\; \sqrt\rho\, b\, w_i w_j\,(\rho^{D/2} + \rho^{-D/2})', 28, GOLD),
                       T('the same at j', 22, MUTED)).arrange(DOWN, aligned_edge=LEFT, buff=0.2)
        panel(steps, below=dD, buff=0.4)
        self.at('fl6', 'Look at vertex i')
        self.play(FadeIn(steps[0]), Indicate(vi, color=GOLD), run_time=0.8)
        self.at('fl6', 'Conservation says')
        surplus = VGroup(*[Arrow(Pi, Pi + 1.25 * np.array([math.cos(math.radians(a)), math.sin(math.radians(a)), 0]), buff=0.36,
                                 color=BWD, stroke_width=3, tip_length=0.15) for a in (140, 180, 220)])
        self.play(FadeIn(steps[1]), LaggedStart(*[GrowArrow(s_) for s_ in surplus], lag_ratio=0.2), run_time=1.0)
        self.at('fl6', 'But none of those')
        self.play(FadeIn(steps[2]), run_time=0.7)
        self.at('fl6', 'so to export')
        back = VGroup(*[Arrow(Pi + 1.25 * np.array([math.cos(math.radians(a + 8)), math.sin(math.radians(a + 8)), 0]), Pi, buff=0.36,
                              color=FWD, stroke_width=2, tip_length=0.13) for a in (140, 180, 220)])
        self.play(FadeIn(steps[3]), LaggedStart(*[GrowArrow(s_) for s_ in back], lag_ratio=0.2), run_time=1.0)
        self.at('fl6', 'Doing the arithmetic')
        self.play(FadeIn(steps[4]), run_time=0.8)
        self.at('fl6', 'The same holds at j')
        self.play(FadeIn(steps[5]), Indicate(vj, color=GOLD), run_time=0.8)
        self.until(end)

        end = self.say('fl7')
        self.play(FadeOut(steps[:4]), FadeOut(steps[5]), steps[4].animate.next_to(dD, DOWN, buff=0.4).align_to(dD, LEFT), run_time=0.6)
        chain = VGroup(M(r'\text{through } k \;=\; (\rho + 1)\, w_k^2', 30),
                       M(r'\text{multiply: }\ \rho + 1 \;\ge\; 2\sqrt\rho\; b\, \cosh(L D)', 30),
                       M(r'\rho + 1 = 2\sqrt\rho \cosh L \ \ \Rightarrow\ \ \cosh L \;\ge\; b\,\cosh(LD)', 30),
                       M(r'b \ge 1 \ \ \Rightarrow\ \ D \le 1', 38, GOLD)).arrange(DOWN, aligned_edge=LEFT, buff=0.28)
        panel(chain, below=steps[4], buff=0.45)
        self.play(FadeIn(chain[0]), run_time=0.7)
        self.at('fl7', 'Multiply the two bounds')
        self.play(FadeIn(chain[1]), run_time=0.8)
        self.at('fl7', 'With L equal')
        self.play(FadeIn(chain[2]), run_time=0.8)
        self.at('fl7', 'And b, the number')
        self.play(Write(chain[3]), run_time=1.0)
        self.until(end)

        end = self.say('fl7q')
        qq = T('Where did we use whole-number arrow counts?', 26, GOLD).move_to([-3.3, -2.3, 0])
        self.play(FadeIn(qq), run_time=0.5)
        self.until(end)
        self.pause_card(self.beats['fl7q']['pause'], where=[-3.3, -3.2, 0])

        end = self.say('fl7a')
        hb = SurroundingRectangle(chain[3][0][0:3], color=NEG, buff=0.08)
        self.play(Create(hb), FadeOut(qq), run_time=0.6)
        ev = VGroup(T('counts ≥ 1: no failure in 12,000 random tests', 22, POS),
                    T('counts < 1 allowed: the inequality really fails', 22, NEG)).arrange(DOWN, aligned_edge=LEFT, buff=0.12)
        ev.move_to([-3.3, -2.4, 0])
        self.at('fl7a', 'Allow fractional')
        self.play(FadeIn(ev[1]), run_time=0.6)
        self.at('fl7a', 'while with counts')
        self.play(FadeIn(ev[0]), run_time=0.6)
        self.until(end)

        end = self.say('fl8')
        self.play(FadeOut(VGroup(ev, hb)), run_time=0.4)
        eqc = VGroup(M(r'D = 1 \ \Rightarrow\ \text{equality everywhere}', 30),
                     T('every edge: a single arrow, equal w at both ends', 22, MUTED),
                     T('every vertex has exactly two neighbours', 22, MUTED),
                     T('⇒ a cycle of single arrows: affine, no ρ > 1', 24, NEG)).arrange(DOWN, aligned_edge=LEFT, buff=0.14)
        eqc.move_to([-3.3, -2.35, 0])
        self.play(FadeIn(eqc[0]), run_time=0.6)
        self.at('fl8', 'every edge at i and j')
        self.play(FadeIn(eqc[1]), run_time=0.6)
        self.at('fl8', 'Counting the flow')
        self.play(FadeIn(eqc[2]), run_time=0.6)
        self.at('fl8', 'So the quiver is')
        self.play(FadeIn(eqc[3]), run_time=0.6)
        self.at('fl8', 'This proves Theorem M')
        done = panel(badge('D < 1:  every step in (0, 2).  Theorem M  ∎', GOLD, 26), y=-3.4)
        self.play(FadeIn(done, scale=1.1), run_time=0.8)
        self.until(end, extra=0.4)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)


class SliceChamber(Narrated):
    def construct(self):
        nodes = strip_nodes()
        SC = 0.78; Y0 = 1.9; ROWY = {2: 0.7, 1: 0.0, 0: -0.7}
        pos = {}
        for (m, i, x) in nodes:
            if -5.6 < x * SC < 6.6:
                pos[(m, i)] = np.array([x * SC, Y0 + ROWY[i], 0])
        order = sorted(pos, key=lambda k: pos[k][0])
        # cutoff at the u of flow.json (strip u-values are proportional to the data's by YM/YP vs c/a)
        sl = FD['slice']; fac = (YM[1] / YP[1]) / TRI['r'][1]
        ucut = sl['u'] * fac
        uval = lambda k: RHO ** (-2 * k[0]) * RHO ** -2 * YM[k[1]] / YP[k[1]]
        lit = {k for k in pos if uval(k) < ucut}
        dots = {k: Dot(pos[k], radius=0.1, color=GOLD if k in lit else VCOL[k[1]]).set_opacity(1 if k in lit else 0.45) for k in order}
        arrows = VGroup()
        for a in range(len(order)):
            for b in (a + 1, a + 2):
                if b < len(order):
                    arrows.add(Arrow(pos[order[a]], pos[order[b]], buff=0.14, stroke_width=2.2, tip_length=0.14, color=WALL))
        xs_lit = min(pos[k][0] for k in lit); xs_dark = max(pos[k][0] for k in pos if k not in lit)
        xc = (xs_lit + xs_dark) / 2
        cut = DashedLine([xc, Y0 + 1.15, 0], [xc, Y0 - 1.15, 0], color=GOLD, stroke_width=4)

        end = self.say('sl1')
        ttl = T('The axis point lies in the slice’s chamber', 30, GOLD).to_edge(UP, buff=0.3)
        self.play(FadeIn(ttl), FadeIn(arrows), FadeIn(VGroup(*dots.values())), run_time=1.0)
        self.at('sl1', 'and light up')
        self.play(Create(cut), run_time=0.6)
        first = []
        for i in range(3):
            row = [k for k in order if k[1] == i and k in lit]
            first.append(row[0])
        ring = VGroup(*[Circle(radius=0.2, color=INK, stroke_width=3).move_to(pos[k]) for k in first])
        self.at('sl1', 'By Theorem M')
        lab = VGroup(T('no arrow leaves the lit region  ⇒  a slice', 24), M(r'\Rightarrow\ Q_\Sigma \text{ and its chamber of simple roots } \gamma_1,\gamma_2,\gamma_3', 28)).arrange(
            DOWN, buff=0.12).move_to(UP * 0.5)
        self.play(Create(ring), FadeIn(lab[0]), run_time=0.8)
        self.play(FadeIn(lab[1]), run_time=0.6)
        self.until(end)

        end = self.say('sl2')
        self.play(FadeOut(lab), run_time=0.4)
        q2 = T('Is the axis point inside that chamber?', 26, GOLD).move_to(UP * 0.5)
        self.play(FadeIn(q2), run_time=0.5)
        self.at('sl2', 'Each simple root')
        rows = VGroup(); W = 4.6; X0 = -2.2
        info = {0: 'in- and out-arrows', 1: 'sink: no out-arrows', 2: 'source: no in-arrows'}
        for k, rw in enumerate(sl['rows']):
            y = -1.05 - 0.95 * k
            A, B, fA, fB, u = rw['A'], rw['B'], rw['fA'], rw['fB'], sl['u']
            tA = lambda t: X0 + W * math.log(t / A) / math.log(B / A)
            fmax = max(rw['fA'], rw['fB'], rw['fu'])
            fpt = lambda t: y + 0.55 * (t * ((fB - fA) / (B - A)) + (fA - A * (fB - fA) / (B - A))) / fmax
            base = Line([X0, y, 0], [X0 + W, y, 0], color=WALL, stroke_width=2)
            ts = [A * (B / A) ** (s_ / 40) for s_ in range(41)]
            curve = VMobject(color=VCOL[k], stroke_width=4); curve.set_points_smoothly([np.array([tA(t), fpt(t), 0]) for t in ts])
            ends = VGroup(Dot([X0, fpt(A), 0], radius=0.06, color=VCOL[k]), Dot([X0 + W, fpt(B), 0], radius=0.06, color=VCOL[k]))
            lbl = M(r'\varphi_u(\gamma_%d)' % (k + 1), 28, VCOL[k]).next_to(base, LEFT, buff=0.35)
            nt = T(info[k], 20, MUTED).next_to(base, RIGHT, buff=0.3)
            umark = DashedLine([tA(u), y - 0.12, 0], [tA(u), y + 0.65, 0], color=GOLD, stroke_width=2.5)
            rows.add(VGroup(base, curve, ends, lbl, nt, umark))
        axl = VGroup(T('left end: u(x_k)', 18, MUTED).next_to(rows[2][0], DOWN, buff=0.12).align_to(rows[2][0], LEFT),
                     T('right end: u(τx_k)', 18, MUTED).next_to(rows[2][0], DOWN, buff=0.12).align_to(rows[2][0], RIGHT))
        self.play(FadeOut(q2), LaggedStart(*[FadeIn(VGroup(r[0], r[3], r[4])) for r in rows], lag_ratio=0.2), FadeIn(axl), run_time=1.0)
        self.at('sl2', 'At the left end')
        self.play(*[FadeIn(r[2]) for r in rows], run_time=0.8)
        self.at('sl2', 'A straight line')
        self.play(*[Create(r[1]) for r in rows], run_time=1.4)
        self.at('sl2', 'And our u lies')
        self.play(*[Create(r[5]) for r in rows], run_time=0.8)
        self.at('sl2', 'So the axis point')
        ok = T('φ_u > 0 on every wall  ⇒  inside the slice’s chamber: triangular, acyclic', 24, GOLD).move_to(UP * 0.5)
        self.play(FadeIn(ok), run_time=0.7)
        self.until(end)

        end = self.say('sl3')
        self.play(FadeOut(ok), run_time=0.3)
        bon = VGroup(T('every axis point off the walls is a generic target', 24),
                     T('p and q never vanish on a real root', 24)).arrange(DOWN, buff=0.12).move_to(UP * 0.5)
        self.play(FadeIn(bon), run_time=0.8)
        self.until(end, extra=0.4)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)
