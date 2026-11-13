"""Chapter 1: the question."""
from common import *

SQ = [np.array(p) for p in ([-2.0, 1.7, 0], [2.0, 1.7, 0], [2.0, -1.7, 0], [-2.0, -1.7, 0])]
LT4 = {(0, 2): 0.3, (1, 3): 0.3}


def at(points, shift):
    return [p + shift for p in points]


class Title(Narrated):
    def construct(self):
        t = T('Is This Quiver Secretly Acyclic?', 54, INK)
        sub = T('deciding mutation-acyclicity, with proof', 30, MUTED).next_to(t, DOWN, buff=0.35)
        line = Line(LEFT * 4, RIGHT * 4, color=GOLD, stroke_width=3).next_to(sub, DOWN, buff=0.4)
        self.play(FadeIn(t, shift=0.3 * UP), FadeIn(sub), Create(line), run_time=0.9)
        self.wait(1.4)
        self.play(FadeOut(VGroup(t, sub, line)), run_time=0.5)


class Hook(Narrated):
    def construct(self):
        B = from_upper([0, 7, -110, -5, 79, -379], 4)
        pos = at(SQ, LEFT * 2.2)
        end = self.say('hook1')
        q = quiver_mob(B, pos, label_t=LT4)
        self.play(LaggedStart(*[GrowFromCenter(v) for v in q.verts], lag_ratio=0.15), run_time=1.2)
        self.play(LaggedStart(*[GrowArrow(e) for e in q.edges.values()], lag_ratio=0.2), run_time=2.0)
        self.play(LaggedStart(*[FadeIn(w) for w in q.weights.values()], lag_ratio=0.15), run_time=1.2)
        cyc = [(0, 2), (1, 2), (1, 3), (0, 3)]
        self.play(LaggedStart(*[Indicate(q.edges[k], color=NEG, scale_factor=1.05) for k in cyc], lag_ratio=0.25),
                  run_time=2.0)
        self.play(Indicate(q.weights[(2, 3)], color=GOLD, scale_factor=1.6), run_time=1.2)
        ask = panel(VGroup(T('Mutate until there are', 30), T('no oriented cycles?', 30, GOLD)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.15), y=2.4)
        self.play(FadeIn(ask), run_time=0.8)
        self.until(end)

        end = self.say('hook2')
        seq = [2, 3, 1, 4, 2]
        hist = VGroup()
        cur = q; Bc = B
        for idx, k in enumerate(seq):
            Bn = mutate(Bc, k - 1)
            nq = quiver_mob(Bn, pos, label_t=LT4)
            lab = M(r'\mu_%d' % k, 50, GOLD)
            if idx == 0:
                lab.next_to(ask, DOWN, buff=0.6).align_to(ask, LEFT)
            else:
                lab.next_to(hist[-1], RIGHT, buff=0.35)
            hist.add(lab)
            self.play(FadeIn(lab, shift=0.2 * DOWN), *quiver_transition(cur, nq, k - 1), run_time=1.3)
            self.remove(*cur.edges.values(), *cur.weights.values())
            self.add(nq)
            cur, Bc = nq, Bn
        done = panel(T('acyclic', 34, POS), below=hist, buff=0.5)
        self.play(FadeIn(done, scale=1.2), run_time=0.7)
        self.until(end)

        end = self.say('hook3')
        info = panel(VGroup(T('built backwards from', 26, MUTED), T('the acyclic quiver', 26, MUTED)).arrange(
            DOWN, aligned_edge=LEFT, buff=0.1), below=done, buff=0.6)
        self.play(FadeIn(info), run_time=0.8)
        self.wait(2.0)
        cnt = panel(M(r'4\cdot 3^4 = 324 \text{ paths of length } 5', 34), below=info, buff=0.5)
        self.play(Write(cnt), run_time=1.5)
        deep = panel(T('...and how deep should you look?', 26, NEG), below=cnt, buff=0.35)
        self.play(FadeIn(deep), run_time=0.8)
        self.until(end, extra=0.3)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)


class Twins(Narrated):
    def construct(self):
        Q = from_upper([1, 2, -2, 0, -2, 2], 4)
        Qp = from_upper([-1, 2, 0, 0, -2, -2], 4)
        small = [p * 0.72 for p in SQ]
        posL = at(small, LEFT * 3.9 + UP * 0.7); posR = at(small, RIGHT * 3.9 + UP * 0.7)
        end = self.say('twins1')
        qa = quiver_mob(Q, posL, r=0.26, wsize=24, label_t=LT4)
        qb = quiver_mob(Qp, posR, r=0.26, wsize=24, label_t=LT4)
        self.play(FadeIn(qa), FadeIn(qb), run_time=1.2)
        la = M('Q', 44).next_to(qa, UP, buff=0.3); lb = M(r"Q'", 44).next_to(qb, UP, buff=0.3)
        src = T('Fomin and Neville', 24, MUTED).to_edge(UP, buff=0.25)
        self.play(FadeIn(la), FadeIn(lb), FadeIn(src), run_time=0.7)
        self.wait(2.5)
        ya = T('already acyclic', 30, POS).next_to(qb, DOWN, buff=0.45)
        self.play(FadeIn(ya), run_time=0.7)
        self.wait(1.2)
        na = T('never acyclic', 30, NEG).next_to(qa, DOWN, buff=0.45)
        self.play(FadeIn(na), run_time=0.7)
        self.until(end)

        end = self.say('twins2')
        self.until(end)
        self.pause_card(self.beats['twins2']['pause'], where=[0, -2.9, 0])

        end = self.say('twins3')
        c1 = VGroup(T('search:', 28, MUTED), T('can prove YES, never NO', 28)).arrange(RIGHT, buff=0.25)
        c1.move_to([0, -2.4, 0])
        self.play(FadeIn(c1), run_time=0.8)
        self.wait(3.0)
        c2 = VGroup(T('invariants:', 28, MUTED), T('cannot tell these two apart', 28)).arrange(RIGHT, buff=0.25)
        c2.next_to(c1, DOWN, buff=0.3)
        self.play(FadeIn(c2), run_time=0.8)
        br = DoubleArrow(qa.get_right() + RIGHT * 0.25, qb.get_left() + LEFT * 0.25, color=MUTED, stroke_width=3,
                         buff=0).shift(DOWN * 0.3)
        brl = VGroup(T('companions', 22, MUTED), T('related by', 22, MUTED), T('braid moves', 22, MUTED)).arrange(
            DOWN, buff=0.06).next_to(br, UP, buff=0.12)
        self.play(GrowFromCenter(br), FadeIn(brl), run_time=1.0)
        self.until(end)

        end = self.say('twins4')
        self.play(FadeOut(VGroup(c1, c2)), run_time=0.5)
        goal = VGroup(T('Goal: a search that knows when to stop', 32, GOLD),
                      T('and proves its YES with a certificate', 28, INK)).arrange(DOWN, buff=0.2).move_to([0, -2.5, 0])
        self.play(FadeIn(goal[0], shift=0.2 * UP), run_time=0.8)
        self.wait(3.0)
        self.play(FadeIn(goal[1]), run_time=0.8)
        self.until(end, extra=0.3)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)


class Roadmap(Narrated):
    def construct(self):
        end = self.say('road1')
        names = [('1', 'Receipt', 'checking a YES'), ('2', 'Search', 'finding a receipt'),
                 ('3', 'Never misses', 'why a NO is right'), ('4', 'Always halts', 'YES or NO, always'),
                 ('5', 'Fast', 'polynomial time')]
        cards = VGroup()
        for num, title, sub in names:
            box = RoundedRectangle(width=2.5, height=2.1, corner_radius=0.2, stroke_color=WALL, fill_color=BG,
                                   fill_opacity=1)
            g = VGroup(T(num, 38, GOLD), T(title, 26), T(sub, 18, MUTED)).arrange(DOWN, buff=0.2).move_to(box)
            cards.add(VGroup(box, g))
        cards.arrange(RIGHT, buff=0.22).move_to(UP * 0.8)
        times = [0.8, 3.2, 3.0, 3.0, 3.0]
        for c, w in zip(cards, times):
            self.wait(w)
            self.play(FadeIn(c, shift=0.3 * UP), run_time=0.6)
        self.until(end)

        end = self.say('road2')
        note = VGroup(T('Rank 3: a closed-form answer exists', 28),
                      T('(Beineke, Brüstle and Hille)', 24, MUTED),
                      T('We use rank 3 to see the geometry.', 28, GOLD),
                      T('The algorithm works in every rank.', 28)).arrange(DOWN, buff=0.2).move_to(DOWN * 2.2)
        self.play(FadeIn(note[0]), FadeIn(note[1]), run_time=0.8)
        self.wait(3.5)
        self.play(FadeIn(note[2]), run_time=0.7)
        self.wait(2.5)
        self.play(FadeIn(note[3]), run_time=0.7)
        self.until(end, extra=0.3)
        self.play(FadeOut(Group(*self.mobjects)), run_time=0.6)
