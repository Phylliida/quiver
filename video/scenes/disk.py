"""Chapter 3.4-3.6: the hyperbolic picture, the tempting idea, the Coxeter axis."""
import random
from common import *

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
        root_lbl = T('each root  =  a wall', 28, INK).to_edge(RIGHT, buff=0.8).shift(UP * 2.5)
        self.play(FadeIn(root_lbl), run_time=0.5)
        self.play(LaggedStart(*[Create(m) for m in wall_group], lag_ratio=0.002), run_time=5.5)

        fund = [c for c in chambers if c['depth'] == 0][0]
        tri = disk.ideal_triangle(fund['verts'], stroke_width=0, fill_color=INK, fill_opacity=0.16)
        corners = VGroup(*[Dot(disk.pt(v), radius=0.07, color=INK) for v in fund['verts']])
        ch_lbl = T('chambers: ideal triangles', 28, INK).next_to(root_lbl, DOWN, buff=0.35, aligned_edge=LEFT)
        inf_lbl = T('corners at infinity', 24, MUTED).next_to(ch_lbl, DOWN, buff=0.2, aligned_edge=LEFT)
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
        basis_lbl = M(r'\{\gamma_1,\gamma_2,\gamma_3\}\ \text{is a basis}', 34).next_to(inf_lbl, DOWN, buff=0.6,
                                                                                       aligned_edge=LEFT)
        self.play(Write(basis_lbl), run_time=1.4)
        q_lbl = T('Which chamber?', 34, GOLD).next_to(basis_lbl, DOWN, buff=0.5, aligned_edge=LEFT)
        self.play(FadeIn(q_lbl, shift=0.2 * UP), run_time=0.8)
        self.until(end)

        # ---------------- beat tempt1: test chambers one by one
        end = self.say('tempt1')
        self.play(FadeOut(VGroup(root_lbl, ch_lbl, inf_lbl, basis_lbl, q_lbl, glabels, fw)), run_time=0.6)
        test_hdr = VGroup(T('Test each triangle:', 28),
                          T('is U on its 3 roots an', 24, MUTED),
                          T('acyclic Euler matrix?', 24, MUTED)).arrange(DOWN, aligned_edge=LEFT, buff=0.12)
        test_hdr.to_edge(RIGHT, buff=0.6).shift(UP * 2.6)
        self.play(FadeIn(test_hdr), run_time=0.8)
        patch = [c for c in chambers if c['depth'] <= PATCH_DEPTH]
        n_patch = len(patch); n_gold = sum(c['acyclic'] for c in patch)
        random.seed(3)
        off = [c for c in patch if not c['acyclic'] and 1 <= c['depth'] <= 3]
        samples = [fund] + random.sample(off, 4)
        counter = VGroup(T('tested:', 26, MUTED), Integer(0, font_size=34, color=INK)).arrange(RIGHT)
        counter.to_edge(RIGHT, buff=1.4).shift(DOWN * 2.9)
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
            verdict = T('acyclic' if ok else 'not acyclic', 28, GOLD if ok else NEG)
            grp = VGroup(mat, verdict).arrange(DOWN, buff=0.3).to_edge(RIGHT, buff=1.0).shift(UP * 0.2)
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
                       T('How many pass?', 34, GOLD)).arrange(DOWN, buff=0.2).to_edge(RIGHT, buff=1.0).shift(UP * 0.3)
        self.play(FadeIn(guess), counter[1].animate.set_value(n_patch), run_time=1.0)
        self.until(end)
        self.pause_card(self.beats['tempt1']['pause'])

        # ---------------- beat tempt2: only the axis chain passes
        end = self.say('tempt2')
        gold = sorted([c for c in chambers if c['acyclic']], key=lambda c: sum(v.real for v in c['verts']))
        gold_patch = [c for c in gold if c['depth'] <= PATCH_DEPTH]
        gold_mobs = VGroup(*[disk.ideal_triangle(c['verts'], stroke_color=GOLD, stroke_width=1.5, fill_color=GOLD,
                                                 fill_opacity=0.55) for c in gold])
        ans = VGroup(T('%d pass' % len(gold_patch), 44, GOLD), T('out of %d' % n_patch, 28, MUTED)).arrange(DOWN, buff=0.15)
        ans.move_to(guess)
        self.play(wall_group.animate.set_stroke(opacity=0.35), FadeOut(tri), FadeOut(corners),
                  ReplacementTransform(guess, ans), run_time=1.0)
        self.play(LaggedStart(*[FadeIn(g) for g in gold_mobs], lag_ratio=0.12), run_time=3.0)
        lesson = VGroup(T('reflections preserve the pairing,', 24, INK),
                        T('not the arrow directions', 24, NEG)).arrange(DOWN, aligned_edge=LEFT, buff=0.12)
        lesson.next_to(ans, DOWN, buff=0.7)
        self.play(FadeIn(lesson), run_time=0.8)
        self.until(end)

        # ---------------- beat axis1: eigenvector endpoints, the axis, c as a glide reflection
        end = self.say('axis1')
        self.play(FadeOut(VGroup(test_hdr, counter, ans, lesson)), run_time=0.6)
        axis = Line(disk.pt(-1), disk.pt(1), color=GOLD, stroke_width=4)
        ep_dot = Dot(disk.pt(1), radius=0.1, color=GOLD); em_dot = Dot(disk.pt(-1), radius=0.1, color=GOLD)
        ep_l = M(r'\rho', 40, GOLD).next_to(ep_dot, RIGHT, buff=0.15)
        em_l = M(r'1/\rho', 40, GOLD).next_to(em_dot, LEFT, buff=0.15)
        ax_lbl = T('the Coxeter axis', 30, GOLD).to_edge(RIGHT, buff=0.8).shift(UP * 2.6)
        self.play(Create(axis), FadeIn(ax_lbl), run_time=1.6)
        rho_lbl = M(r'\rho = 9+4\sqrt5 \approx %.2f' % rho, 36, GOLD).next_to(ax_lbl, DOWN, buff=0.5, aligned_edge=LEFT)
        self.play(Write(rho_lbl), run_time=1.6)
        self.play(GrowFromCenter(ep_dot), GrowFromCenter(em_dot), FadeIn(ep_l), FadeIn(em_l), run_time=1.0)
        self.wait(2.5)

        # glide: translate by log(rho) along the axis, then reflect across it
        marker_c = gold[[i for i, c in enumerate(gold) if c['depth'] == 0][0]]
        tr = ValueTracker(0.0); fl = ValueTracker(0.0)

        def G(z):
            k = math.tanh(tr.get_value() / 2)
            w = (z + k) / (1 + k * z)
            s = math.cos(math.pi * fl.get_value())
            return complex(w.real, w.imag * s)

        def moving():
            ws = VGroup(*[wall_mob(w, G, 0.35) for w in vis if arc_size(G(w['ends'][0]), G(w['ends'][1])) > 0.02])
            gs = VGroup(*[disk.ideal_triangle([G(v) for v in c['verts']], stroke_color=GOLD, stroke_width=1.5,
                                              fill_color=GOLD, fill_opacity=0.55) for c in gold])
            mk = disk.ideal_triangle([G(v) for v in marker_c['verts']], stroke_color=INK, stroke_width=4,
                                     fill_color=INK, fill_opacity=0.45)
            return VGroup(ws, gs, mk)
        mov = always_redraw(moving)
        self.remove(wall_group, gold_mobs); self.add(mov)
        self.bring_to_front(axis, ep_dot, em_dot)
        c_lbl = VGroup(M(r'c\ =\ \text{slide} + \text{flip}', 36), T('(a glide reflection)', 24, MUTED))
        c_lbl.arrange(DOWN, aligned_edge=LEFT, buff=0.15).next_to(rho_lbl, DOWN, buff=0.6, aligned_edge=LEFT)
        self.play(FadeIn(c_lbl), run_time=0.6)
        self.play(tr.animate.set_value(math.log(rho)), run_time=3.5, rate_func=smooth)
        self.play(fl.animate.set_value(1.0), run_time=1.6, rate_func=smooth)
        steps = T('the marked chamber moved 3 steps along the chain', 22, MUTED).next_to(c_lbl, DOWN, buff=0.3,
                                                                                      aligned_edge=LEFT)
        self.play(FadeIn(steps), run_time=0.6)
        self.until(end)

        # ---------------- beat axis2: target functions along the axis
        end = self.say('axis2')
        mov.clear_updaters()
        self.play(FadeOut(steps), FadeOut(c_lbl), run_time=0.5)
        s_tr = ValueTracker(-0.55)
        tgt = always_redraw(lambda: Dot(disk.pt(complex(s_tr.get_value(), 0)), radius=0.11, color=WHITE))
        fml = M(r'\varphi_s \;=\; s\,\lambda_+ \;+\; s^{-1}\lambda_-', 40).next_to(rho_lbl, DOWN, buff=0.7, aligned_edge=LEFT)
        sub = VGroup(M(r'\lambda_\pm:\ \text{eigenvectors of } c', 30, MUTED),
                     M(r'\text{for } \rho \text{ and } 1/\rho', 30, MUTED)).arrange(DOWN, aligned_edge=LEFT, buff=0.12)
        sub.next_to(fml, DOWN, buff=0.3, aligned_edge=LEFT)
        self.play(FadeIn(tgt), Write(fml), run_time=1.5)
        self.play(FadeIn(sub), run_time=0.8)
        self.play(s_tr.animate.set_value(0.55), run_time=4.0, rate_func=there_and_back_with_pause)
        badge = VGroup(RoundedRectangle(width=5.6, height=0.8, corner_radius=0.2, stroke_color=POS, fill_opacity=0),
                       T('computed from B and the order alone', 24, POS))
        badge[1].move_to(badge[0]); badge.next_to(sub, DOWN, buff=0.6, aligned_edge=LEFT)
        self.play(FadeIn(badge), run_time=0.6)
        self.until(end, extra=0.8)
