"""Chapter 3 (except the disk scene): companion, key fact, moves, descent, algorithm."""
from common import *
from common import _sf

TRI = [np.array(p) for p in ([-1.6, -1.1, 0], [0.0, 1.4, 0], [1.6, -1.1, 0])]
B3 = from_upper([58, -574, 10], 3)
U3 = [[1, -58, 574], [0, 1, -10], [0, 0, 1]]
CV = [[12, 6, 1], [1, 0, 2], [-12, -1, -20]]


def mat(rows, size=32, h=1.0, v=0.7, colors=None):
    m = Matrix(rows, element_to_mobject_config=dict(font_size=size), h_buff=h, v_buff=v)
    if colors:
        for (i, j), c in colors.items():
            m.get_entries()[i * len(rows[0]) + j].set_color(c)
    return m


class Companion(Narrated):
    def construct(self):
        shift = LEFT * 3.4 + DOWN * 0.2
        pos = [p + shift for p in TRI]
        end = self.say('comp1')
        q = quiver_mob(B3, pos)
        self.play(FadeIn(q), run_time=1.0)
        order = VGroup(T('order:', 26, MUTED), T('1, 2, 3', 30)).arrange(RIGHT, buff=0.2).next_to(q, DOWN, buff=0.5)
        self.play(FadeIn(order), run_time=0.6)
        blank = [['', '', ''] for _ in range(3)]
        U = mat(U3, 32, h=1.3, v=0.6, colors={(0, 2): NEG})
        U.move_to(RIGHT * 2.6 + UP * 1.9)
        Ul = M('U =', 40).next_to(U, LEFT, buff=0.25)
        self.play(FadeIn(Ul), FadeIn(U.get_brackets()), run_time=0.6)
        ent = U.get_entries()
        self.play(*[FadeIn(ent[4 * i]) for i in range(3)], run_time=0.8)          # diagonal ones
        self.wait(0.8)
        for (i, j, e) in [(0, 1, (0, 1)), (0, 2, (0, 2)), (1, 2, (1, 2))]:
            self.play(Indicate(q.edges[e], color=GOLD), FadeIn(ent[3 * i + j], scale=1.3), run_time=1.0)
            self.wait(0.6)
        self.play(*[FadeIn(ent[3 * i + j]) for i in range(3) for j in range(3) if i > j], run_time=0.6)
        nm = T('the unipotent companion', 26, MUTED).next_to(U, DOWN, buff=0.25)
        self.play(FadeIn(nm), run_time=0.6)
        self.until(end)

        end = self.say('comp2')
        qq = T('acyclic quiver, order along its arrows:', 26).next_to(nm, DOWN, buff=0.45)
        qq2 = T('what sign is above the diagonal?', 26, GOLD).next_to(qq, DOWN, buff=0.15)
        self.play(FadeIn(qq), FadeIn(qq2), run_time=0.8)
        self.until(end)
        self.pause_card(self.beats['comp2']['pause'], where=[0, -3.3, 0])

        end = self.say('comp3')
        self.play(FadeOut(VGroup(qq, qq2)), run_time=0.4)
        U0 = mat([[1, -2, -2], [0, 1, -2], [0, 0, 1]], 28, h=1.0, v=0.55, colors={(0, 1): GOLD, (0, 2): GOLD, (1, 2): GOLD})
        lab0 = T('acyclic (2,2,2):', 24, MUTED)
        g0 = VGroup(lab0, U0).arrange(RIGHT, buff=0.3).next_to(nm, DOWN, buff=0.35)
        self.play(FadeIn(g0), run_time=0.8)
        eul = T('all ≤ 0: the Euler matrix of an acyclic quiver', 24, GOLD).next_to(g0, DOWN, buff=0.25)
        self.play(FadeIn(eul), run_time=0.8)
        self.wait(2.5)
        cyc = T('with cycles: some entry > 0, in every order', 24, NEG).next_to(eul, DOWN, buff=0.2)
        self.play(FadeIn(cyc), Indicate(ent[2], color=NEG, scale_factor=1.4), run_time=1.0)
        self.until(end, extra=0.3)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)


class KeyFact(Narrated):
    def construct(self):
        end = self.say('key1')
        hdr = T('Take a seed with exchange matrix B', 30).to_edge(UP, buff=0.5)
        self.play(FadeIn(hdr), run_time=0.7)
        vecs = VGroup()
        for a, v in enumerate(CV):
            col = POS if all(x >= 0 for x in v) else NEG
            vecs.add(VGroup(M(r'w_%d =' % (a + 1), 34, col), M(r'(%d,\ %d,\ %d)' % tuple(v), 34, col)).arrange(RIGHT, buff=0.2))
        vecs.arrange(DOWN, aligned_edge=LEFT, buff=0.3).move_to(LEFT * 4.9 + UP * 0.6)
        vl = T('its c-vectors, Speyer–Thomas order', 22, MUTED).next_to(vecs, UP, buff=0.3).align_to(vecs, LEFT)
        self.play(FadeIn(vl), LaggedStart(*[FadeIn(v, shift=0.2 * RIGHT) for v in vecs], lag_ratio=0.3), run_time=1.6)
        U0 = np.array([[1, -2, -2], [0, 1, -2], [0, 0, 1]])
        G = [[int(np.array(CV[a]) @ U0 @ np.array(CV[b])) for b in range(3)] for a in range(3)]
        assert G == U3
        grid = mat(G, 32, h=1.3, colors={(0, 2): NEG}).move_to(RIGHT * 4.4 + UP * 0.6)
        glab = M(r'\big(\chi_{Q_0}(w_a, w_b)\big)_{a,b} =', 34).next_to(grid, LEFT, buff=0.25)
        self.play(FadeIn(glab), FadeIn(grid.get_brackets()), run_time=0.8)
        ents = grid.get_entries()
        for i in range(3):
            for j in range(3):
                self.play(FadeIn(ents[3 * i + j], scale=1.2), run_time=0.3)
        eq = VGroup(M(r'=\ U(B)', 44, GOLD), T('exactly the companion!', 26, GOLD)).arrange(DOWN, buff=0.15)
        eq.next_to(grid, DOWN, buff=0.5)
        self.play(FadeIn(eq, scale=1.1), run_time=0.8)
        euler_note = VGroup(M(r'\chi_{Q_0}', 26, MUTED), T('= Euler form of Q₀ (its acyclic matrix)', 22, MUTED)).arrange(RIGHT, buff=0.15).to_edge(DOWN, buff=0.4)
        self.play(FadeIn(euler_note), run_time=0.6)
        self.until(end)

        end = self.say('key1b')
        self.play(FadeOut(euler_note), FadeOut(eq), run_time=0.4)
        why = T('why: the c-vectors form an exceptional sequence', 26, GOLD).move_to(DOWN * 1.2)
        self.play(FadeIn(why), run_time=0.7)
        self.wait(8.5)
        regs = [([(0, 0), (1, 1), (2, 2)], GOLD, 'diagonal = 1: each one is exceptional'),
                ([(1, 0), (2, 0), (2, 1)], QCOL, 'below = 0: nothing maps backwards, in any degree'),
                ([(0, 1), (0, 2), (1, 2)], PCOL, 'above = −b: the Speyer–Thomas / NZ formula')]
        expl = VGroup()
        for k, (cells, col, txt) in enumerate(regs):
            boxes = VGroup(*[SurroundingRectangle(ents[3 * i + j], buff=0.1, color=col, stroke_width=3) for i, j in cells])
            line = VGroup(Square(0.22, color=col, fill_color=col, fill_opacity=0.8), T(txt, 24)).arrange(RIGHT, buff=0.25)
            expl.add(line)
            line.move_to(DOWN * (1.9 + 0.55 * k)).align_to([-5.6, 0, 0], LEFT)
            self.play(Create(boxes), FadeIn(line, shift=0.1 * RIGHT), run_time=0.8)
            self.wait([5.5, 6.5, 5.0][k])
        self.until(end)

        end = self.say('key2')
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)
        left = VGroup(M(r'U(B)', 48), T('from B alone', 24, MUTED)).arrange(DOWN, buff=0.15).move_to(LEFT * 4.2 + UP * 1.5)
        right = VGroup(M(r'\text{Euler matrix of } Q_0', 40, GOLD), T('acyclic shape', 24, MUTED)).arrange(
            DOWN, buff=0.15).move_to(RIGHT * 3.4 + UP * 1.5)
        arr = Arrow(left.get_right(), right.get_left(), color=GOLD, buff=0.3, stroke_width=4)
        al = T('change of basis Γ', 26, GOLD).next_to(arr, UP, buff=0.15)
        self.play(FadeIn(left), run_time=0.7)
        self.wait(2.5)
        self.play(GrowArrow(arr), FadeIn(al), FadeIn(right), run_time=1.2)
        self.wait(3.0)
        box = VGroup(T('In the new basis Γ:', 28),
                     M(r'\text{coordinates of } e_1,\dots,e_n \;=\; \text{the c-vectors}', 36, GOLD)).arrange(DOWN, buff=0.25)
        box.move_to(DOWN * 0.8)
        self.play(FadeIn(box), run_time=1.0)
        self.wait(2.5)
        fin = badge('finding the basis  =  finding the receipt', GOLD, 30).next_to(box, DOWN, buff=0.6)
        self.play(FadeIn(fin, scale=1.1), run_time=0.8)
        self.until(end, extra=0.3)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)


class Moves(Narrated):
    def construct(self):
        end = self.say('move1')
        hdr = T('Allowed moves: reflections', 34).to_edge(UP, buff=0.45)
        self.play(FadeIn(hdr), run_time=0.6)
        S = [[U3[i][j] + U3[j][i] for j in range(3)] for i in range(3)]
        pf = M(r'(x,y) = x^{\mathsf T}(U+U^{\mathsf T})\,y', 36).move_to([-3.4, 2.5, 0])
        self.play(Write(pf), run_time=1.4)
        Sm = mat(S, 28, h=1.2, v=0.55)
        sl = M(r'U + U^{\mathsf T} =', 32)
        sg = VGroup(sl, Sm).arrange(RIGHT, buff=0.2).move_to([-3.4, 0.9, 0])
        self.play(FadeIn(sg), run_time=1.0)
        refl = VGroup(M(r'(v,v) = 2:', 34, MUTED), M(r's_v(x) = x - (v,x)\,v', 40, GOLD)).arrange(RIGHT, buff=0.3)
        panel(refl, y=2.5)
        self.play(FadeIn(refl), run_time=1.0)
        keep = panel(VGroup(T('integer pairings  ⇒  lattice kept', 24, MUTED), T('(v,v) = 2  ⇒  pairing kept', 24, MUTED)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.08), below=refl, buff=0.25)
        self.play(FadeIn(keep), run_time=0.6)
        self.wait(2.0)
        mv = VGroup(T('basic move:', 26, MUTED),
                    M(r'\gamma_i \leftarrow s_{\gamma_j}(\gamma_i) = \gamma_i - (\gamma_j,\gamma_i)\,\gamma_j', 36)).arrange(
            RIGHT, buff=0.3).move_to([0, -1.0, 0])
        self.play(FadeIn(mv), run_time=1.0)
        self.wait(1.5)
        g2 = M(r'\gamma_2 = (0,-1,0)', 30, VCOL[1]); g3 = M(r'\gamma_3 = (0,0,1)', 30, VCOL[2])
        pr = M(r'(\gamma_2,\gamma_3) = -(U+U^{\mathsf T})_{23} = 10', 30)
        res = M(r'\gamma_3 - 10\,\gamma_2 = (0,10,1)', 32, GOLD)
        ex = VGroup(VGroup(g2, g3).arrange(RIGHT, buff=0.6), pr, res).arrange(DOWN, buff=0.22).next_to(mv, DOWN, buff=0.3)
        self.play(FadeIn(ex[0]), run_time=0.6)
        self.wait(1.0)
        e23 = Sm.get_entries()[5]
        self.play(FadeIn(pr), Indicate(e23, color=GOLD, scale_factor=1.6), run_time=1.0)
        self.wait(1.5)
        self.play(FadeIn(res), run_time=0.8)
        self.until(end)

        end = self.say('move2')
        self.play(FadeOut(ex), FadeOut(mv), run_time=0.4)
        cx = VGroup(M(r'c = s_{e_1} s_{e_2} s_{e_3} = -\,U^{-1}U^{\mathsf T}', 42, GOLD),
                    T('the Coxeter matrix', 24, MUTED)).arrange(DOWN, buff=0.15).move_to([0, -2.4, 0])
        self.play(Write(cx[0]), run_time=1.6)
        self.play(FadeIn(cx[1]), run_time=0.5)
        self.wait(1.0)
        why = VGroup(VGroup(T('reflect in e₃, then e₂, then e₁:', 24, MUTED), T('each changes one coordinate', 24, MUTED)).arrange(
                         DOWN, aligned_edge=LEFT, buff=0.06),
                     M(r'\Rightarrow\ U\,y = -U^{\mathsf T} x,\ \text{ i.e. } y = c\,x', 32)).arrange(DOWN, aligned_edge=LEFT, buff=0.15)
        why.move_to([0, -0.85, 0]).align_to([-6.4, 0, 0], LEFT)
        self.play(FadeIn(why[0]), run_time=0.6)
        self.wait(3.5)
        self.play(FadeIn(why[1]), run_time=0.8)
        self.wait(2.5)
        tbl = VGroup(
            VGroup(T('reflections preserve', 24, MUTED), M(r'(x,y)', 30)).arrange(RIGHT, buff=0.2),
            VGroup(T('c also preserves', 24, MUTED), M(r'x^{\mathsf T} U y', 30, GOLD)).arrange(RIGHT, buff=0.2),
            T('(the arrow directions)', 22, GOLD)).arrange(DOWN, aligned_edge=LEFT, buff=0.15)
        panel(tbl, below=keep, buff=0.45)
        self.play(FadeIn(tbl[0]), run_time=0.6)
        self.wait(1.5)
        self.play(FadeIn(tbl[1]), FadeIn(tbl[2]), run_time=0.8)
        self.wait(2.5)
        chk = panel(M(r'c^{\mathsf T}\, U\, c = U', 36, GOLD), below=tbl, buff=0.3)
        self.play(FadeIn(chk), run_time=0.7)
        self.until(end, extra=0.3)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)


class Descent(Narrated):
    def construct(self):
        d, walls, chambers = load_hyper()
        dd = json.load(open(os.path.join(DATA, 'descent3.json')))
        disk = Disk(center=LEFT * 2.6, radius=3.45)
        wg, gg, gold = tessellation(disk, walls, chambers, wall_op=0.45, gold_op=0.25)
        circle = Circle(radius=disk.r, color=INK, stroke_width=2.5).move_to(disk.c)
        axis = Line(disk.pt(-1), disk.pt(1), color=GOLD, stroke_width=3, stroke_opacity=0.8)
        x = np.array(dd['phi_vec_Q0'])          # the target point x_s (s = 1.37) in Q0 coordinates
        target = vec_point(x)
        tdot = Dot(disk.pt(target), radius=0.1, color=WHITE)
        steps = dd['steps']

        def basis_walls(k):
            return VGroup(*[disk.geodesic(*root_ends(steps[k]['L'][i]), stroke_color=VCOL[i], stroke_width=5)
                            for i in range(3)])

        def perps(k):
            """dashed geodesics from the target, perpendicular to each basis wall."""
            g = VGroup()
            for i in range(3):
                v = np.array(steps[k]['L'][i], float); f = x - _sf(x, v) / 2 * v
                pts = [vec_point((1 - t) * x + t * f) for t in np.linspace(0, 1, 40)]
                g.add(DashedVMobject(disk.path(pts, stroke_color=VCOL[i], stroke_width=3), num_dashes=14))
            return g

        def bars(k):
            g = VGroup()
            for i in range(3):
                h = steps[k]['heights'][i]
                lab = M(r'\varphi_s(\gamma_%d)' % (i + 1), 28, VCOL[i])
                bar = Rectangle(width=max(h / 1.4 * 2.6, 0.04), height=0.34, stroke_width=0, fill_color=VCOL[i],
                                fill_opacity=0.85)
                num = T('%.3f' % h, 22, MUTED)
                row = VGroup(lab, bar, num).arrange(RIGHT, buff=0.25)
                bar.align_to(lab.get_right() + RIGHT * 0.25, LEFT)
                num.next_to(bar, RIGHT, buff=0.2)
                g.add(row)
            g.arrange(DOWN, aligned_edge=LEFT, buff=0.28)
            return panel(g, y=1.25)

        end = self.say('desc1')
        self.play(FadeIn(circle), FadeIn(wg), FadeIn(gg), Create(axis), run_time=1.5)
        self.at('desc1', 'Fix s')
        self.play(GrowFromCenter(tdot), run_time=0.6)
        tl = VGroup(T('target', 22, INK), M(r's = 1.37', 26)).arrange(RIGHT, buff=0.2).next_to(tdot, DOWN, buff=0.12)
        tl.add_background_rectangle(color=BG, opacity=0.75, buff=0.06)
        self.play(FadeIn(tl), run_time=0.4)
        self.at('desc1', 'We keep a basis')
        bw = basis_walls(0)
        self.play(Create(bw), run_time=1.2)
        self.at('desc1', 'with signs flipped')
        st = panel(VGroup(T('start:', 24, MUTED), M(r'\gamma_1 = -e_1,\ \ \gamma_2 = -e_2,\ \ \gamma_3 = e_3', 28)).arrange(
            RIGHT, buff=0.2), y=-0.3)
        self.play(FadeIn(st), run_time=0.6)
        self.at('desc1', 'Each bar shows')
        hl = panel(VGroup(M(r'\text{bar } i \;=\; \text{height } \varphi_s(\gamma_i)', 30),
                          T('= K · sinh(distance from the target to wall i)', 21, MUTED)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.12), y=2.95)
        br = bars(0)
        self.play(FadeIn(hl), FadeIn(br), run_time=1.0)
        self.at('desc1', 'and the dashed lines')
        pp = perps(0)
        self.play(Create(pp), run_time=1.2)
        self.at('desc1', 'Then repeat one move')
        rule = panel(VGroup(T('repeat: if reflecting one vector', 24), T('in another lowers its height, do it', 24)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.1), y=-1.3)
        self.play(FadeIn(rule), run_time=0.8)
        self.at('desc1', 'Each move subtracts')
        eu = panel(VGroup(M(r'\gamma_i \leftarrow \gamma_i - (\gamma_j,\gamma_i)\,\gamma_j', 30),
                          T("one subtraction: Euclid's algorithm, in a lattice", 22, GOLD)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.15), below=rule, buff=0.3)
        self.play(FadeIn(eu), run_time=0.6)
        self.until(end)

        end = self.say('desc2')
        self.play(FadeOut(VGroup(rule, eu)), run_time=0.4)
        mvl = None
        texts = {(2, 1, 10): r'\gamma_3 \leftarrow \gamma_3 - 10\,\gamma_2', (0, 2, 6): r'\gamma_1 \leftarrow \gamma_1 - 6\,\gamma_3',
                 (1, 0, 2): r'\gamma_2 \leftarrow \gamma_2 - 2\,\gamma_1', (2, 1, 2): r'\gamma_3 \leftarrow \gamma_3 - 2\,\gamma_2'}
        cues = ['Ten copies', 'Six copies', 'Then two', 'and two again']
        for k in range(1, len(steps)):
            self.at('desc2', cues[k - 1])
            i, j, a = steps[k]['move']
            nb = basis_walls(k); nbar = bars(k); npp = perps(k)
            lbl = panel(M(texts[(i, j, a)], 38, VCOL[i]), y=-0.3)
            anims = [Transform(bw[i], nb[i]), Transform(pp[i], npp[i]), Transform(br, nbar),
                     FadeOut(st) if k == 1 else FadeOut(mvl), FadeIn(lbl)]
            self.play(*anims, run_time=1.3)
            mvl = lbl
        self.at('desc2', 'Now no move helps')
        ob = panel(VGroup(T('no move helps:', 26), T('all pairings ≤ 0  (obtuse)', 26, GOLD)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.1), y=-1.5)
        self.play(FadeIn(ob), run_time=0.7)
        self.at('desc2', 'The three walls bound')
        fund = [c for c in chambers if c['depth'] == 0][0]
        tri = disk.ideal_triangle(fund['verts'], stroke_width=0, fill_color=WHITE, fill_opacity=0.25)
        self.play(FadeIn(tri), Flash(tdot, color=WHITE), run_time=1.0)
        self.until(end)

        end = self.say('desc3')
        self.play(FadeOut(VGroup(br, mvl, ob, hl, pp, tl)), run_time=0.5)
        G = mat([[1, -2, -2], [0, 1, -2], [0, 0, 1]], 30, h=1.0, colors={(0, 1): GOLD, (0, 2): GOLD, (1, 2): GOLD})
        gl = M(r'\text{U on new basis} =', 32)
        gg_ = panel(VGroup(gl, G).arrange(RIGHT, buff=0.25), y=2.6)
        self.play(FadeIn(gg_), run_time=0.8)
        qpos = [np.array(p) * 0.5 + np.array([PANEL_X + 1.5, 0.75, 0]) for p in ([-1.6, -1.0, 0], [0, 1.2, 0], [1.6, -1.0, 0])]
        qa = quiver_mob(from_upper([2, 2, 2], 3), qpos, r=0.2, wsize=18, sw=2.5)
        qal = T('acyclic!', 26, GOLD).next_to(qa, RIGHT, buff=0.4)
        self.play(FadeIn(qa), FadeIn(qal), run_time=0.8)
        self.wait(2.0)
        rows = VGroup()
        for a, v in enumerate(CV):
            col = POS if all(x >= 0 for x in v) else NEG
            rows.add(M(r'e_%d \mapsto (%d,\ %d,\ %d)' % ((a + 1,) + tuple(v)), 32, col))
        rows.arrange(DOWN, aligned_edge=LEFT, buff=0.18)
        rl = T('coordinates in the new basis:', 24, MUTED)
        rg = panel(VGroup(rl, rows).arrange(DOWN, aligned_edge=LEFT, buff=0.2), y=-1.2)
        self.play(FadeIn(rl), LaggedStart(*[FadeIn(r) for r in rows], lag_ratio=0.5), run_time=3.0)
        ck = panel(T('receipt: conditions 1, 2, 3  ✓', 26, GOLD), y=-3.1)
        self.play(FadeIn(ck, scale=1.1), run_time=0.8)
        self.until(end, extra=0.3)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)


class Soundness(Narrated):
    def construct(self):
        R = CV; U = U3; sg = [1, 1, -1]
        end = self.say('snd1')
        hdr = T('Why the receipt always passes', 34, GOLD).to_edge(UP, buff=0.4)
        self.play(FadeIn(hdr), run_time=0.7)
        rows = VGroup(*[M(r'r_%d = (%d,\ %d,\ %d)' % ((k + 1,) + tuple(R[k])), 34, POS if sg[k] > 0 else NEG) for k in range(3)])
        rows.arrange(DOWN, aligned_edge=LEFT, buff=0.2)
        rl = M(r'r_k = \text{new coordinates of } c^m e_k', 30, MUTED)
        left = VGroup(rl, rows).arrange(DOWN, aligned_edge=LEFT, buff=0.3).move_to([-4.3, 1.4, 0])
        Um = mat(U, 30, h=1.15, v=0.55, colors={(0, 2): NEG})
        ug = VGroup(M('U =', 34), Um).arrange(RIGHT, buff=0.2).move_to([-4.4, -1.5, 0])
        self.play(FadeIn(left), FadeIn(ug), run_time=1.0)
        self.until(end)

        X0 = -1.4

        def cond(num, title, formula, y):
            n_ = T(num, 34, GOLD)
            body = VGroup(T(title, 28, GOLD), formula).arrange(DOWN, aligned_edge=LEFT, buff=0.12)
            g = VGroup(n_, body).arrange(RIGHT, buff=0.35, aligned_edge=UP)
            if g.width > 8.1:
                g.scale_to_fit_width(8.1)
            g.move_to([0, y, 0]).align_to([X0, 0, 0], LEFT)
            return g

        end = self.say('snd2')
        c1 = cond('1', 'real roots', M(r'e_k = \pm\,(\text{reflections})(\gamma_j),\quad c \in W', 32), 2.3)
        self.play(FadeIn(c1, shift=0.1 * RIGHT), run_time=0.8)
        self.wait(9.0)
        k1 = T('new basis = simple roots  ⇒  rows are real roots', 24).next_to(c1, DOWN, buff=0.12).align_to(c1[1], LEFT)
        self.play(FadeIn(k1), run_time=0.6)
        self.wait(2.5)
        ch1 = M(r'(12,6,1) \xrightarrow{s_1} (2,6,1) \xrightarrow{s_2} (2,0,1) \xrightarrow{s_1} e_3\ \checkmark', 30, POS)
        ch1.next_to(k1, DOWN, buff=0.12).align_to(k1, LEFT)
        self.play(FadeIn(ch1), run_time=0.8)
        self.until(end)

        end = self.say('snd3')
        c2 = cond('2', 'same sign  ⇒  pairing ≤ 0', M(r'(r_a, r_b) = (e_a, e_b)_U = U_{ab}', 32), 0.05)
        self.play(FadeIn(c2, shift=0.1 * RIGHT), run_time=0.8)
        self.wait(6.5)
        st_ = VGroup(T('sign test:', 24, MUTED), M(r'U_{ab} \le 0', 30)).arrange(RIGHT, buff=0.2).next_to(c2, DOWN, buff=0.12).align_to(c2[1], LEFT)
        self.play(FadeIn(st_), run_time=0.6)
        self.wait(2.5)
        ex = M(r'(r_1, r_2) = U_{12} = -58\ \checkmark', 30, POS).next_to(st_, RIGHT, buff=0.5)
        self.play(FadeIn(ex), Indicate(Um.get_entries()[1], color=GOLD, scale_factor=1.6), run_time=1.0)
        self.until(end)

        end = self.say('snd4')
        c3 = cond('3', 'product = Coxeter element', M(r's_{r_1}\cdots s_{r_n} = \theta\, c\, \theta^{-1} = s_1\cdots s_n', 32), -1.8)
        self.play(FadeIn(c3, shift=0.1 * RIGHT), run_time=0.8)
        self.wait(7.0)
        sw = VGroup(T('negative before positive:', 24, MUTED), M(r'U_{ab} = 0 \Rightarrow \text{commute}', 30)).arrange(
            RIGHT, buff=0.2).next_to(c3, DOWN, buff=0.12).align_to(c3[1], LEFT)
        self.play(FadeIn(sw), run_time=0.6)
        self.wait(5.0)
        ex3 = T('here the negative row is already last  ✓', 22, POS).next_to(sw, DOWN, buff=0.1).align_to(sw, LEFT)
        self.play(FadeIn(ex3), run_time=0.6)
        self.until(end)

        end = self.say('snd5')
        self.play(FadeOut(VGroup(c1, k1, ch1, c2, st_, ex, c3, sw, ex3)), run_time=0.5)
        fin = VGroup(T('Speyer–Thomas  ⇒  a seed with c-vectors r₁, …, rₙ', 28),
                     VGroup(T('Nakanishi–Zelevinsky:', 26, MUTED),
                            M(r'b^t_{ab} = \chi(r_b, r_a) - \chi(r_a, r_b)', 36),
                            M(r'= U_{ba} - U_{ab} = b_{\sigma_a \sigma_b}', 36)).arrange(DOWN, aligned_edge=LEFT, buff=0.12),
                     T('⇒  B is mutation-equivalent to the acyclic quiver', 30, GOLD)).arrange(DOWN, aligned_edge=LEFT, buff=0.35)
        if fin.width > 8.1:
            fin.scale_to_fit_width(8.1)
        fin.move_to([0, 0.7, 0]).align_to([X0, 0, 0], LEFT)
        for f in fin:
            self.play(FadeIn(f, shift=0.1 * RIGHT), run_time=0.7)
            self.wait(2.6)
        b = badge('only integer arithmetic + two published theorems', INK, 24).next_to(fin, DOWN, buff=0.6).align_to(fin, LEFT)
        if b.get_right()[0] > 6.9:
            b.scale_to_fit_width(6.9 - b.get_left()[0])
        self.play(FadeIn(b), run_time=0.7)
        self.until(end, extra=0.3)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)


class Algorithm(Narrated):
    def construct(self):
        end = self.say('alg1')
        lines = [('for each ordering σ of the vertices:', None, 'For each ordering sigma'),
                 ('    U ← companion of B in the order σ', None, 'build the companion U'),
                 ('    c ← −U⁻¹Uᵀ', 'the Coxeter matrix', 'and the Coxeter matrix c'),
                 ('    ρ ← largest eigenvalue of c', 'real, > 1', 'Compute rho'),
                 ('    λ₊, λ₋ ← row eigenvectors of c', 'λ₊c = ρλ₊,  λ₋c = λ₋/ρ', 'and the row eigenvectors'),
                 ('    for each of n+1 fixed numbers s > 0:', 'the target sits at s on the axis', 'Then try n plus one'),
                 ('        φ ← s·λ₊ + s⁻¹·λ₋', 'φ(v) = height of v', 'with height function phi s'),
                 ('        Γ ← descent from e₁,…,eₙ toward φ', 'Γ = final basis γ₁,…,γₙ', 'and we descend'),
                 ('        if U on Γ is triangular:', None, 'If U on the final basis'),
                 ('            test the receipt   →  YES', None, 'test the receipt'),
                 ('no ordering gave a receipt   →  NO', None, 'If none does')]
        cw = Text('M' * 20, font='DejaVu Sans Mono', font_size=22).width / 20     # Text drops leading spaces
        code = VGroup(*[Text(l.lstrip(), font='DejaVu Sans Mono', font_size=22, color=INK) for l, _, _ in lines]).arrange(
            DOWN, aligned_edge=LEFT, buff=0.16)
        for k, (l, _, _) in enumerate(lines):
            code[k].shift(RIGHT * cw * (len(l) - len(l.lstrip())))
        code[9].set_color(POS); code[10].set_color(NEG)
        col_x = max(code[k].get_right()[0] for k, (_, cm, _) in enumerate(lines) if cm) + 0.6
        notes = VGroup(); has = []
        for k, (_, cm, _) in enumerate(lines):
            if cm:
                t = T(cm, 21, MUTED)
                t.move_to(code[k], coor_mask=np.array([0, 1, 0])).shift((col_x - t.get_left()[0]) * RIGHT)
                notes.add(t); has.append(t)
            else:
                notes.add(VMobject())
        box = SurroundingRectangle(VGroup(code, *has), buff=0.3, corner_radius=0.15, color=WALL)
        g = VGroup(box, code, notes)
        g.scale_to_fit_width(min(g.width, 13.4)).move_to(UP * 0.55)
        self.play(Create(box), run_time=0.6)
        for k, (_, cm, phrase) in enumerate(lines):
            self.at('alg1', phrase)
            self.play(FadeIn(code[k], shift=0.1 * RIGHT), *([FadeIn(notes[k])] if cm else []), run_time=0.5)
        self.at('alg1', 'Why n plus one')
        why = T('n+1 values of s: at most n can land exactly on a wall', 24, GOLD).next_to(box, DOWN, buff=0.3)
        self.play(FadeIn(why, shift=0.1 * UP), Indicate(code[5], color=GOLD, scale_factor=1.03), run_time=1.0)
        self.until(end)
        self.play(FadeOut(why), g.animate.scale(0.66).to_edge(UP, buff=0.2), run_time=0.8)

        end = self.say('alg1b')
        fin = VGroup(T('special case: all eigenvalues of c on the unit circle', 26, GOLD),
                     T('⇒ Dynkin or affine type ⇒ finite mutation class, all |bᵢⱼ| ≤ 2', 24),
                     T('(Felikson–Shapiro–Tumarkin)  ⇒  search the whole class', 24, MUTED)).arrange(DOWN, buff=0.15).move_to(DOWN * 2.3)
        for f in fin:
            self.play(FadeIn(f, shift=0.1 * UP), run_time=0.6)
            self.wait(3.0)
        self.until(end)
        self.play(FadeOut(fin), run_time=0.4)

        end = self.say('alg2')
        req = VGroup(
            VGroup(T('Soundness', 28, GOLD), T('every YES is right', 24), T('the receipt  ✓', 22, GOLD)).arrange(DOWN, buff=0.12),
            VGroup(T('Completeness', 28, GOLD), T('every mutation-acyclic', 24), T('quiver gets a YES', 24), T('chapter 4', 22, MUTED)).arrange(DOWN, buff=0.12),
            VGroup(T('Halting', 28, GOLD), T('always stops with', 24), T('YES or NO', 24), T('chapter 5', 22, MUTED)).arrange(DOWN, buff=0.12),
        ).arrange(RIGHT, buff=1.0, aligned_edge=UP).move_to(DOWN * 2.3)
        for r in req:
            self.play(FadeIn(r, shift=0.2 * UP), run_time=0.7)
            self.wait(2.5)
        self.until(end, extra=0.3)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)
