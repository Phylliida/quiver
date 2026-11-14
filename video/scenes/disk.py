"""Chapter 3.4-3.6: the hyperbolic picture, the tempting idea, the Coxeter axis."""
import random
from common import *
from common import _sf

U0 = np.array([[1, -2, -2], [0, 1, -2], [0, 0, 1]])
PATCH_DEPTH = 9


def chi_gram(simple):
    P = np.array(simple)
    return P @ U0 @ P.T


def acyclic_order(G):
    n = len(G); rem = list(range(n)); order = []
    while rem:
        cand = [v for v in rem if all(G[x][v] == 0 for x in rem if x != v)]
        if not cand:
            return None
        order.append(cand[0]); rem.remove(cand[0])
    return order


class DiskScene(Narrated):
    def construct(self):
        d, walls, chambers = load_hyper()
        rho = d['rho']
        disk = Disk(center=LEFT * 2.6, radius=3.45)
        self.disk = disk

        # ---------------- beat disk1: cone -> disk -> walls -> one ideal triangle
        end = self.say('disk1')
        apex = disk.c + DOWN * 3.2
        ell = Ellipse(width=4.6, height=1.0, color=INK, stroke_width=2).move_to(disk.c + UP * 1.6)
        l1 = Line(apex, ell.get_left(), color=INK, stroke_width=2)
        l2 = Line(apex, ell.get_right(), color=INK, stroke_width=2)
        cone_lbl = M(r'(v,v) < 0', 34).next_to(ell, RIGHT, buff=0.5).shift(DOWN * 0.9)
        self.play(Create(l1), Create(l2), Create(ell), run_time=2.2)
        self.play(FadeIn(cone_lbl), run_time=0.8)
        self.wait(1.4)
        circle = Circle(radius=disk.r, color=INK, stroke_width=2.5).move_to(disk.c)
        self.play(Transform(ell, circle), FadeOut(l1), FadeOut(l2), FadeOut(cone_lbl), run_time=2.0)
        self.remove(ell); self.add(circle)
        h_lbl = T('hyperbolic plane', 26, MUTED).next_to(circle, DOWN, buff=0.15)
        self.play(FadeIn(h_lbl), run_time=0.6)

        vis = [w for w in walls if arc_size(*w['ends']) > 0.025]
        vis.sort(key=lambda w: -arc_size(*w['ends']))

        def wall_mob(w, f=lambda z: z, op=1.0):
            e0, e1 = f(w['ends'][0]), f(w['ends'][1])
            s = arc_size(e0, e1)
            return disk.geodesic(e0, e1, stroke_color=WALL, stroke_width=0.5 + 2.4 * s / math.pi,
                                 stroke_opacity=op * min(1.0, 0.35 + s))
        wall_group = VGroup(*[wall_mob(w) for w in vis])
        root_lbl = panel(T('each root  =  a wall', 28, INK), y=2.6)
        self.play(FadeIn(root_lbl), run_time=0.5)
        self.play(LaggedStart(*[Create(m) for m in wall_group], lag_ratio=0.002), run_time=5.5)

        fund = [c for c in chambers if c['depth'] == 0][0]
        tri = disk.ideal_triangle(fund['verts'], stroke_width=0, fill_color=INK, fill_opacity=0.16)
        corners = VGroup(*[Dot(disk.pt(v), radius=0.07, color=INK) for v in fund['verts']])
        ch_lbl = panel(T('chambers: ideal triangles', 28, INK), below=root_lbl)
        inf_lbl = panel(T('corners at infinity', 24, MUTED), below=ch_lbl, buff=0.18)
        self.play(FadeIn(tri), FadeIn(ch_lbl), run_time=1.0)
        self.play(LaggedStart(*[GrowFromCenter(c) for c in corners], lag_ratio=0.3), FadeIn(inf_lbl), run_time=1.2)
        self.until(end)

        # ---------------- beat disk2: three walls -> a basis; which chamber?
        end = self.say('disk2')
        fw = VGroup(*[disk.geodesic(fund['verts'][i], fund['verts'][(i + 1) % 3], stroke_color=VCOL[i], stroke_width=5)
                      for i in range(3)])
        glabels = VGroup()
        for i in range(3):
            a, b = fund['verts'][i], fund['verts'][(i + 1) % 3]
            mid = geodesic_points(a, b)[20]
            glabels.add(M(r'\gamma_%d' % (i + 1), 34, VCOL[i]).move_to(disk.pt(mid * 0.82)))
        self.play(Create(fw), run_time=1.2)
        self.play(FadeIn(glabels), run_time=0.6)
        basis_lbl = panel(M(r'\{\gamma_1,\gamma_2,\gamma_3\}\ \text{is a basis}', 34), below=inf_lbl, buff=0.6)
        self.play(Write(basis_lbl), run_time=1.4)
        q_lbl = panel(T('Which chamber?', 34, GOLD), below=basis_lbl, buff=0.5)
        self.play(FadeIn(q_lbl, shift=0.2 * UP), run_time=0.8)
        self.until(end)

        # ---------------- beat tempt1: test chambers one by one
        end = self.say('tempt1')
        self.play(FadeOut(VGroup(root_lbl, ch_lbl, inf_lbl, basis_lbl, q_lbl, glabels, fw, tri, corners)), run_time=0.6)
        test_hdr = VGroup(T('Test each triangle:', 28),
                          T('is U on its 3 roots an', 24, MUTED),
                          T('acyclic Euler matrix?', 24, MUTED)).arrange(DOWN, aligned_edge=LEFT, buff=0.12)
        panel(test_hdr, y=2.6)
        self.play(FadeIn(test_hdr), run_time=0.8)
        patch = [c for c in chambers if c['depth'] <= PATCH_DEPTH]
        n_patch = len(patch); n_gold = sum(c['acyclic'] for c in patch)
        random.seed(3)
        off = [c for c in patch if not c['acyclic'] and 1 <= c['depth'] <= 3]
        samples = [fund] + random.sample(off, 4)
        counter = VGroup(T('tested:', 26, MUTED), Integer(0, font_size=34, color=INK)).arrange(RIGHT)
        panel(counter, y=-2.9)
        self.play(FadeIn(counter), run_time=0.4)
        prev = None
        for k, c in enumerate(samples):
            G = chi_gram(c['simple']).astype(int)
            ok = c['acyclic']
            o = acyclic_order(G) if ok else list(range(3))
            Gs = [[G[o[i]][o[j]] for j in range(3)] for i in range(3)]
            mat = Matrix(Gs, element_to_mobject_config=dict(font_size=30)).scale(0.85)
            for i in range(3):
                for j in range(3):
                    if i < j and Gs[i][j] > 0:
                        mat.get_entries()[3 * i + j].set_color(NEG)
            verdict = T('acyclic' if ok else 'no ordering makes it acyclic', 26, GOLD if ok else NEG)
            grp = panel(VGroup(mat, verdict).arrange(DOWN, buff=0.3, aligned_edge=LEFT), y=0.2)
            hl = disk.ideal_triangle(c['verts'], stroke_color=GOLD if ok else NEG, stroke_width=3,
                                     fill_color=GOLD if ok else NEG, fill_opacity=0.35)
            anims = [FadeIn(hl), FadeIn(grp), counter[1].animate.set_value(k + 1)]
            if prev is not None:
                anims += [FadeOut(prev[0]), FadeOut(prev[1])]
            self.play(*anims, run_time=0.9)
            self.wait(1.4 if k == 0 else 0.9)
            prev = (hl, grp)
        self.play(FadeOut(prev[0]), FadeOut(prev[1]), run_time=0.5)
        guess = VGroup(T('in this patch:', 26, MUTED),
                       T('%d triangles' % n_patch, 34, INK),
                       T('How many pass?', 34, GOLD)).arrange(DOWN, buff=0.2, aligned_edge=LEFT)
        panel(guess, y=0.3)
        self.play(FadeIn(guess), counter[1].animate.set_value(n_patch), run_time=1.0)
        self.until(end)
        self.pause_card(self.beats['tempt1']['pause'], where=[PANEL_X + 2.1, -1.7, 0])

        # ---------------- beat tempt2: only the axis chain passes
        end = self.say('tempt2')
        gold = sorted([c for c in chambers if c['acyclic']], key=lambda c: sum(v.real for v in c['verts']))
        gold_patch = [c for c in gold if c['depth'] <= PATCH_DEPTH]
        gold_mobs = VGroup(*[disk.ideal_triangle(c['verts'], stroke_color=BG, stroke_width=3, fill_color=GOLD,
                                                 fill_opacity=0.62) for c in gold])
        ans = VGroup(T('%d pass' % len(gold_patch), 44, GOLD), T('out of %d' % n_patch, 28, MUTED)).arrange(
            DOWN, buff=0.15, aligned_edge=LEFT)
        panel(ans, y=0.6)
        self.play(wall_group.animate.set_stroke(opacity=0.35), FadeOut(guess), run_time=0.6)
        self.play(FadeIn(ans, shift=0.2 * UP), run_time=0.6)
        self.play(LaggedStart(*[FadeIn(g) for g in gold_mobs], lag_ratio=0.12), run_time=3.0)
        lesson = VGroup(T('reflections preserve the pairing,', 24, INK),
                        T('not the arrow directions', 24, NEG)).arrange(DOWN, aligned_edge=LEFT, buff=0.12)
        panel(lesson, below=ans, buff=0.7)
        self.play(FadeIn(lesson), run_time=0.8)
        self.until(end)

        # ---------------- beat axis1: the eigenvalue rho and the two eigenvectors
        end = self.say('axis1')
        self.play(FadeOut(VGroup(test_hdr, counter, ans, lesson)), run_time=0.6)
        ax_lbl = panel(T('the Coxeter axis', 30, GOLD), y=2.9)
        self.play(FadeIn(ax_lbl), run_time=0.8)
        self.at('axis1', 'every eigenvalue comes paired')
        pair = panel(VGroup(M(r'c^{\mathsf T}\,U\,c = U', 32), T('so eigenvalues pair up:  μ and 1/μ', 22, MUTED)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.12), below=ax_lbl, buff=0.35)
        self.play(FadeIn(pair), run_time=0.8)
        self.at('axis1', 'Here rho is')
        rho_lbl = panel(M(r'\rho = 9+4\sqrt5 \approx %.2f' % rho, 34, GOLD), below=pair, buff=0.35)
        self.play(Write(rho_lbl), run_time=1.4)
        self.at('axis1', 'Call the eigenvectors')
        eig = panel(VGroup(M(r'c\,y_+ = \rho\, y_+', 34), M(r'c\,y_- = \rho^{-1} y_-', 34)).arrange(RIGHT, buff=0.6),
                    below=rho_lbl, buff=0.35)
        self.play(FadeIn(eig, shift=0.1 * UP), run_time=0.8)
        self.until(end)

        # ---------------- beat axis1b: why y+ and y- lie on the boundary circle
        end = self.say('axis1b')
        self.at('axis1b', 'c preserves the pairing')
        d1 = M(r'(y_+,y_+) = (c\,y_+,\,c\,y_+)', 34)
        d2 = M(r'= (\rho\, y_+,\,\rho\, y_+) = \rho^2\,(y_+,y_+)', 34)
        d3 = M(r'\Rightarrow\ (y_+,y_+) = 0', 34, GOLD)
        der = VGroup(d1, d2, d3).arrange(DOWN, aligned_edge=LEFT, buff=0.2)
        d2.shift(RIGHT * 0.5)
        panel(der, below=eig, buff=0.5)
        self.play(Write(d1), run_time=1.2)
        self.at('axis1b', 'But c of y plus')
        self.play(Write(d2), run_time=1.4)
        self.at('axis1b', 'A number equal to')
        self.play(Write(d3), run_time=1.0)
        self.at('axis1b', 'which puts it on the edge')
        edge = panel(T('self-pairing 0  =  edge of the cone  =  the circle', 22, MUTED), below=der, buff=0.3)
        self.play(FadeIn(edge), Indicate(circle, color=GOLD, scale_factor=1.03), run_time=1.2)
        ep_dot = Dot(disk.pt(1), radius=0.11, color=GOLD); em_dot = Dot(disk.pt(-1), radius=0.11, color=GOLD)
        ep_l = M(r'y_+', 34, GOLD).next_to(ep_dot, UP + LEFT, buff=0.06).add_background_rectangle(color=BG, opacity=0.8, buff=0.05)
        em_l = M(r'y_-', 34, GOLD).next_to(em_dot, LEFT, buff=0.1).shift(UP * 0.3)
        self.play(GrowFromCenter(ep_dot), FadeIn(ep_l), run_time=0.8)
        self.at('axis1b', 'The same argument')
        self.play(GrowFromCenter(em_dot), FadeIn(em_l), run_time=0.8)
        self.until(end)

        # ---------------- beat axis1c: the line between them; c slides along it (glide reflection)
        end = self.say('axis1c')
        self.play(FadeOut(VGroup(pair, der, edge)), VGroup(rho_lbl, eig).animate.shift(UP * (pair.height + 0.35)), run_time=0.6)
        axis = Line(disk.pt(-1), disk.pt(1), color=GOLD, stroke_width=4)
        self.play(Create(axis), run_time=1.4)
        self.bring_to_front(ep_dot, em_dot)
        self.at('axis1c', 'so as points of the picture')
        fix = panel(VGroup(T('c fixes both ends', 26), T('⇒  c maps the line to itself', 26)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.12), below=eig, buff=0.45)
        self.play(FadeIn(fix), Flash(ep_dot, color=GOLD), Flash(em_dot, color=GOLD), run_time=1.0)

        # glide: translate by log(rho) along the axis, then reflect across it
        # marker: the gold chamber that the glide carries onto the central (fundamental) chamber
        kk = math.tanh(math.log(rho) / 2)
        glide = lambda z: ((z + kk) / (1 + kk * z)).conjugate()
        fkey = sorted(round(cmath.phase(v), 4) for v in fund['verts'])
        marker_c = [c for c in gold if sorted(round(cmath.phase(glide(v)), 4) for v in c['verts']) == fkey][0]
        tr = ValueTracker(0.0); fl = ValueTracker(0.0)

        def G(z):
            k = math.tanh(tr.get_value() / 2)
            w = (z + k) / (1 + k * z)
            s = math.cos(math.pi * fl.get_value())
            return complex(w.real, w.imag * s)

        def moving():
            ws = VGroup(*[wall_mob(w, G, 0.35) for w in vis if arc_size(G(w['ends'][0]), G(w['ends'][1])) > 0.02])
            gs = VGroup(*[disk.ideal_triangle([G(v) for v in c['verts']], stroke_color=BG, stroke_width=3,
                                              fill_color=GOLD, fill_opacity=0.62) for c in gold])
            mk = disk.ideal_triangle([G(v) for v in marker_c['verts']], stroke_color=INK, stroke_width=4,
                                     fill_color=INK, fill_opacity=0.45)
            return VGroup(ws, gs, mk)
        mov = always_redraw(moving)
        self.remove(wall_group, gold_mobs); self.add(mov)
        self.bring_to_front(axis, ep_dot, em_dot, ep_l, em_l)
        self.at('axis1c', 'In fact c slides')
        c_lbl = VGroup(M(r'c\ =\ \text{slide} + \text{flip}', 34), T('(a glide reflection)', 22, MUTED))
        c_lbl.arrange(DOWN, aligned_edge=LEFT, buff=0.12); panel(c_lbl, below=fix, buff=0.45)
        self.play(FadeIn(c_lbl), run_time=0.6)
        self.play(tr.animate.set_value(math.log(rho)), run_time=3.0, rate_func=smooth)
        self.play(fl.animate.set_value(1.0), run_time=1.4, rate_func=smooth)
        mv_note = panel(T('the marked chamber moved 3 steps along the chain', 20, MUTED), below=c_lbl, buff=0.25)
        self.play(FadeIn(mv_note), run_time=0.5)
        self.at('axis1c', 'A motion of the hyperbolic plane')
        dfn = panel(VGroup(T('axis of c  =  the one line', 26, GOLD), T('that c slides along', 26, GOLD)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.1), below=mv_note, buff=0.45)
        self.play(FadeIn(dfn, shift=0.1 * UP), run_time=0.8)
        self.until(end)

        # ---------------- beat axis2: the coordinate s along the axis
        end = self.say('axis2')
        mov.clear_updaters()
        self.play(FadeOut(VGroup(fix, c_lbl, mv_note, dfn)), run_time=0.5)
        dd = json.load(open(os.path.join(DATA, 'descent3.json')))
        Phi = -np.linalg.inv(U0) @ U0.T
        w_, V_ = np.linalg.eig(Phi)
        ip_ = int(np.argmax(w_.real)); im_ = int(np.argmin(np.where(w_.real > 0, w_.real, np.inf)))
        yp, ym = V_[:, ip_].real, V_[:, im_].real
        x137 = np.array(dd['phi_vec_Q0'])
        coef = np.linalg.lstsq(np.column_stack([yp / 1.37, ym * 1.37]), x137, rcond=None)[0]
        xs = lambda s: coef[0] * yp / s + coef[1] * ym * s          # target point at parameter s (Q0 coords)
        lns = ValueTracker(math.log(1.37))
        tpt = lambda: vec_point(xs(math.exp(lns.get_value())))
        tgt = always_redraw(lambda: Dot(disk.pt(tpt()), radius=0.11, color=WHITE))
        s_read = always_redraw(lambda: VGroup(M(r's =', 30), DecimalNumber(math.exp(lns.get_value()), num_decimal_places=2,
                                                                          font_size=34, color=INK)).arrange(RIGHT, buff=0.12)
                               .next_to(disk.pt(tpt()), DOWN, buff=0.25).add_background_rectangle(color=BG, opacity=0.75, buff=0.06))
        fml = panel(VGroup(M(r'x_s = s^{-1}\,y_+ \;+\; s\,y_-', 36), T('(s > 0, suitably scaled)', 22, MUTED)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.12), below=eig, buff=0.5)
        self.at('axis2', 'Every point on it')
        self.play(FadeIn(tgt), FadeIn(s_read), Write(fml[0]), run_time=1.4)
        self.play(FadeIn(fml[1]), run_time=0.5)
        self.at('axis2', 'Small s is near')
        small_l = T('small s  →', 22, INK).next_to(ep_dot, DOWN + LEFT, buff=0.15).add_background_rectangle(color=BG, opacity=0.75, buff=0.06)
        large_l = T('←  large s', 22, INK).next_to(em_dot, DOWN + RIGHT, buff=0.15).add_background_rectangle(color=BG, opacity=0.75, buff=0.06)
        self.play(FadeIn(small_l), lns.animate.set_value(math.log(0.15)), run_time=1.8)
        self.play(FadeIn(large_l), lns.animate.set_value(math.log(6.0)), run_time=2.4)
        self.play(lns.animate.set_value(math.log(1.37)), run_time=1.4)
        self.at('axis2', 'and the logarithm of s')
        dist = panel(M(r'\log s = \text{distance along the axis}', 30), below=fml, buff=0.4)
        self.play(FadeIn(dist), run_time=0.8)
        self.at('axis2', 'Applying c moves')
        cmv = panel(M(r'c:\ x_s \;\mapsto\; x_{s/\rho}', 34, GOLD), below=dist, buff=0.4)
        self.play(FadeIn(cmv), run_time=0.6)
        self.play(lns.animate.set_value(math.log(1.37 / rho)), run_time=1.6)
        self.wait(0.6)
        self.play(lns.animate.set_value(math.log(1.37)), run_time=1.2)
        self.until(end)

        # ---------------- beat axis2b: the height function phi_s and what a height measures
        end = self.say('axis2b')
        self.play(FadeOut(VGroup(dist, cmv, small_l, large_l, rho_lbl, eig)), run_time=0.5)
        self.play(fml.animate.next_to(ax_lbl, DOWN, buff=0.35).align_to(ax_lbl, LEFT), run_time=0.6)
        self.at('axis2b', 'In formulas')
        hf = VGroup(M(r'\text{height}(v) = \varphi_s(v)', 32),
                    M(r'= s\,\lambda_+(v) + s^{-1}\lambda_-(v)', 32),
                    M(r'\lambda_+ c = \rho\,\lambda_+, \quad \lambda_- c = \rho^{-1}\lambda_-', 30, INK),
                    T('row eigenvectors, computed from B and the order', 20, MUTED)).arrange(DOWN, aligned_edge=LEFT, buff=0.15)
        hf[1].shift(RIGHT * 0.4)
        panel(hf, below=fml, buff=0.4)
        self.play(Write(hf[0]), run_time=1.0)
        self.play(Write(hf[1]), run_time=1.2)
        self.at('axis2b', 'Lambda plus and lambda minus')
        self.play(FadeIn(hf[2]), FadeIn(hf[3]), run_time=0.8)
        self.at('axis2b', 'For a root')
        x = xs(1.37); K = math.sqrt(-2 * _sf(x, x))
        demo = [(np.array([0, 0, -1.0]), VCOL[0]), (np.array([-1, 0, -2.0]), VCOL[1]), (np.array([-12, -6, -1.0]), VCOL[2])]
        perps = VGroup(); dwalls = VGroup(); reads = VGroup()
        for v, col in demo:
            h = _sf(x, v); f = x - h / 2 * v
            dwalls.add(disk.geodesic(*root_ends(v), stroke_color=col, stroke_width=4))
            pts = [vec_point((1 - t) * x + t * f) for t in np.linspace(0, 1, 30)]
            perps.add(DashedVMobject(disk.path(pts, stroke_color=col, stroke_width=3), num_dashes=12))
            reads.add(VGroup(M(r'd = %.2f' % math.asinh(h / K), 28, col), M(r'\varphi_s = %.3f' % h, 28, col)).arrange(RIGHT, buff=0.4))
        reads.arrange(DOWN, aligned_edge=LEFT, buff=0.12)
        rule = VGroup(M(r'\varphi_s(v) = K \sinh(d)', 32, GOLD),
                      T('d = distance from the point to the wall of v', 20, MUTED)).arrange(DOWN, aligned_edge=LEFT, buff=0.1)
        rg = panel(VGroup(rule, reads).arrange(DOWN, aligned_edge=LEFT, buff=0.2), below=hf, buff=0.35)
        self.play(FadeIn(rule), run_time=0.8)
        for k in range(3):
            self.play(Create(dwalls[k]), Create(perps[k]), FadeIn(reads[k]), run_time=1.0)
        self.at('axis2b', 'The point at s is our target')
        tl = T('target', 24, INK).next_to(s_read, DOWN, buff=0.08).add_background_rectangle(color=BG, opacity=0.75, buff=0.06)
        self.play(FadeIn(tl), Flash(tgt.copy().clear_updaters(), color=WHITE), run_time=0.8)
        self.until(end, extra=0.8)
