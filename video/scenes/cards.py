"""Chapter title cards (silent, 2.6 s)."""
from common import *


class _Card(Narrated):
    num, title = '', ''

    def construct(self):
        n = T(self.num, 64, GOLD)
        t = T(self.title, 40, INK)
        g = VGroup(n, t).arrange(RIGHT, buff=0.5)
        line = Line(LEFT * 3, RIGHT * 3, color=WALL, stroke_width=2).next_to(g, DOWN, buff=0.35)
        self.play(FadeIn(g, shift=0.2 * UP), Create(line), run_time=0.8)
        self.wait(1.2)
        self.play(FadeOut(VGroup(g, line)), run_time=0.6)


class Chap1(_Card): num, title = '1', 'The question'
class Chap2(_Card): num, title = '2', 'The receipt'
class Chap3(_Card): num, title = '3', 'Finding the receipt'
class Chap4(_Card): num, title = '4', 'Why it never misses'
class Chap5(_Card): num, title = '5', 'Why it always halts'
class Chap6(_Card): num, title = '6', 'Status and recap'
