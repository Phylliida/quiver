"""Chapter 3 (except the disk scene): companion, key fact, moves, descent, algorithm."""
from common import *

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
        vl = T('its c-vectors, Speyer–Thomas order', 22, MUTED).next_to(vecs, UP, buff=0.3)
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
        euler_note = T('χ_Q₀ = Euler form of Q₀ (its acyclic matrix)', 22, MUTED).to_edge(DOWN, buff=0.4)
        self.play(FadeIn(euler_note), run_time=0.6)
        self.until(end)

        end = self.say('key2')
        self.play(FadeOut(VGroup(hdr, vl, vecs, glab, grid, eq, euler_note)), run_time=0.6)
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
        hdr = T('Allowed moves: reflections', 34).to_edge(UP, buff=0.5)
        self.play(FadeIn(hdr), run_time=0.6)
        S = [[U3[i][j] + U3[j][i] for j in range(3)] for i in range(3)]
        pair = VGroup(M(r'(x,y) = x^{\mathsf T}(U+U^{\mathsf T})\,y', 38),
                      M(r'U + U^{\mathsf T} =', 34)).arrange(DOWN, aligned_edge=LEFT, buff=0.4)
        Sm = mat(S, 30, h=1.3).next_to(pair[1], RIGHT, buff=0.2)
        g1 = VGroup(pair, Sm).move_to(LEFT * 3.2 + UP * 1.2)
        self.play(Write(pair[0]), run_time=1.4)
        self.play(FadeIn(pair[1]), FadeIn(Sm), run_time=1.0)
        refl = VGroup(M(r'(v,v) = 2:', 36, MUTED), M(r's_v(x) \;=\; x - (v,x)\,v', 42, GOLD)).arrange(RIGHT, buff=0.3)
        refl.move_to(RIGHT * 3.3 + UP * 1.6)
        self.play(FadeIn(refl), run_time=1.0)
        keep = T('keeps the lattice and the pairing', 24, MUTED).next_to(refl, DOWN, buff=0.3)
        self.play(FadeIn(keep), run_time=0.6)
        self.wait(2.0)
        mv = VGroup(T('basic move:', 26, MUTED), M(r'\gamma_i \;\leftarrow\; s_{\gamma_j}(\gamma_i) = \gamma_i - (\gamma_j,\gamma_i)\,\gamma_j', 38)).arrange(
            RIGHT, buff=0.3).move_to(DOWN * 0.9)
        self.play(FadeIn(mv), run_time=1.0)
        ex = M(r'\text{e.g. } \gamma_3 \leftarrow \gamma_3 - 10\,\gamma_2:\quad (0,0,1) \mapsto (0,10,1)', 34, INK).next_to(mv, DOWN, buff=0.4)
        self.play(FadeIn(ex), run_time=1.0)
        self.until(end)

        end = self.say('move2')
        self.play(FadeOut(VGroup(ex, keep)), run_time=0.4)
        cx = VGroup(M(r'c \;=\; s_{e_1} s_{e_2} s_{e_3} \;=\; -\,U^{-1}U^{\mathsf T}', 44, GOLD),
                    T('the Coxeter matrix', 24, MUTED)).arrange(DOWN, buff=0.2).move_to(DOWN * 2.5)
        self.play(Write(cx[0]), run_time=1.6)
        self.play(FadeIn(cx[1]), run_time=0.5)
        self.wait(2.0)
        tbl = VGroup(
            VGroup(T('reflections preserve', 24, MUTED), M(r'(x,y)', 32)).arrange(RIGHT, buff=0.2),
            VGroup(T('c also preserves', 24, MUTED), M(r'x^{\mathsf T} U y', 32, GOLD), T('(arrow directions)', 22, GOLD)).arrange(RIGHT, buff=0.2),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.2).next_to(refl, DOWN, buff=0.4).align_to(refl, LEFT)
        self.play(FadeIn(tbl[0]), run_time=0.6)
        self.wait(1.5)
        self.play(FadeIn(tbl[1]), run_time=0.8)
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
        target = vec_point(np.array(dd['phi_vec_Q0']))
        tdot = Dot(disk.pt(target), radius=0.1, color=WHITE)

        end = self.say('desc1')
        self.play(FadeIn(circle), FadeIn(wg), FadeIn(gg), Create(axis), run_time=1.5)
        self.play(GrowFromCenter(tdot), run_time=0.6)
        tl = T('target', 22, INK).next_to(tdot, DOWN, buff=0.12)
        self.play(FadeIn(tl), run_time=0.4)
        hl = panel(T('height of v  =  φ(v)', 28), y=2.9)
        self.play(FadeIn(hl), run_time=0.6)

        steps = dd['steps']

        def basis_walls(k):
            return VGroup(*[disk.geodesic(*root_ends(steps[k]['L'][i]), stroke_color=VCOL[i], stroke_width=5)
                            for i in range(3)])

        def bars(k):
            g = VGroup()
            for i in range(3):
                h = steps[k]['heights'][i]
                lab = M(r'\gamma_%d' % (i + 1), 32, VCOL[i])
                bar = Rectangle(width=max(h / 1.4 * 3.6, 0.04), height=0.36, stroke_width=0, fill_color=VCOL[i],
                                fill_opacity=0.85)
                num = T('%.3f' % h, 22, MUTED)
                row = VGroup(lab, bar, num).arrange(RIGHT, buff=0.25)
                bar.align_to(lab.get_right() + RIGHT * 0.25, LEFT)
                num.next_to(bar, RIGHT, buff=0.2)
                g.add(row)
            g.arrange(DOWN, aligned_edge=LEFT, buff=0.3)
            return panel(g, y=1.4)
        bw = basis_walls(0); br = bars(0)
        st = panel(T('start: ±e₁, ±e₂, ±e₃', 26, MUTED), y=-0.3)
        self.play(Create(bw), FadeIn(br), FadeIn(st), run_time=1.5)
        rule = panel(VGroup(T('repeat: if reflecting one vector', 24), T('in another lowers its height, do it', 24)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.1), y=-1.3)
        self.play(FadeIn(rule), run_time=0.8)
        eu = panel(T("Euclid's algorithm, in a lattice", 24, GOLD), below=rule, buff=0.3)
        self.play(FadeIn(eu), run_time=0.6)
        self.until(end)

        end = self.say('desc2')
        self.play(FadeOut(VGroup(rule, eu)), run_time=0.4)
        mvl = None
        texts = {(2, 1, 10): r'\gamma_3 \leftarrow \gamma_3 - 10\,\gamma_2', (0, 2, 6): r'\gamma_1 \leftarrow \gamma_1 - 6\,\gamma_3',
                 (1, 0, 2): r'\gamma_2 \leftarrow \gamma_2 - 2\,\gamma_1', (2, 1, 2): r'\gamma_3 \leftarrow \gamma_3 - 2\,\gamma_2'}
        for k in range(1, len(steps)):
            i, j, a = steps[k]['move']
            nb = basis_walls(k); nbar = bars(k)
            lbl = panel(M(texts[(i, j, a)], 38, VCOL[i]), y=-0.3)
            anims = [Transform(bw[i], nb[i]), Transform(br, nbar), FadeOut(st) if k == 1 else FadeOut(mvl), FadeIn(lbl)]
            self.play(*anims, run_time=1.6)
            mvl = lbl
            self.wait(0.9)
        ob = panel(VGroup(T('no move helps:', 26), T('all pairings ≤ 0  (obtuse)', 26, GOLD)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.1), y=-1.5)
        self.play(FadeIn(ob), run_time=0.7)
        fund = [c for c in chambers if c['depth'] == 0][0]
        tri = disk.ideal_triangle(fund['verts'], stroke_width=0, fill_color=WHITE, fill_opacity=0.25)
        self.play(FadeIn(tri), Flash(tdot, color=WHITE), run_time=1.0)
        self.until(end)

        end = self.say('desc3')
        self.play(FadeOut(VGroup(br, mvl, ob, hl)), run_time=0.5)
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


class Algorithm(Narrated):
    def construct(self):
        end = self.say('alg1')
        lines = ['for each ordering σ of the vertices:',
                 '    U ← companion of B for σ',
                 '    c ← −U⁻¹Uᵀ ;  ρ, λ₊, λ₋ ← dominant eigen-data',
                 '    Γ ← descent toward the axis  sλ₊ + s⁻¹λ₋',
                 '    if U on Γ is triangular:',
                 '        test the receipt   →  YES',
                 'no ordering gave a receipt   →  NO']
        code = VGroup(*[Text(l, font='DejaVu Sans Mono', font_size=24, color=INK) for l in lines]).arrange(
            DOWN, aligned_edge=LEFT, buff=0.18)
        code[5].set_color(POS); code[6].set_color(NEG)
        box = SurroundingRectangle(code, buff=0.35, corner_radius=0.15, color=WALL)
        g = VGroup(box, code).move_to(UP * 1.2)
        self.play(Create(box), run_time=0.6)
        for i, l in enumerate(code):
            self.play(FadeIn(l, shift=0.1 * RIGHT), run_time=0.5)
            self.wait(1.0 if i < 5 else 0.6)
        self.until(end)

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
