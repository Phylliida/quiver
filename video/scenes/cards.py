"""Chapter title cards with the chapter's guiding question (silent)."""
from common import *


class _Card(Narrated):
    num, title, question = '', '', ''

    def construct(self):
        n = T(self.num, 64, GOLD)
        t = T(self.title, 40, INK)
        g = VGroup(n, t).arrange(RIGHT, buff=0.5)
        line = Line(LEFT * 3, RIGHT * 3, color=WALL, stroke_width=2).next_to(g, DOWN, buff=0.35)
        q = T(self.question, 30, MUTED).next_to(line, DOWN, buff=0.35)
        self.play(FadeIn(g, shift=0.2 * UP), Create(line), run_time=0.8)
        self.play(FadeIn(q), run_time=0.5)
        self.wait(1.7)
        self.play(FadeOut(VGroup(g, line, q)), run_time=0.6)


class Chap1(_Card): num, title, question = '1', 'The question', 'Can a quiver hide that it is acyclic?'
class Chap2(_Card): num, title, question = '2', 'The receipt', 'How do you check a YES?'
class Chap3(_Card): num, title, question = '3', 'Finding the receipt', 'Where does the receipt come from?'
class Chap4(_Card): num, title, question = '4', 'Why it never misses', 'Why can we trust a NO?'
class Chap5(_Card): num, title, question = '5', 'Why it always halts', 'Why does the search always stop?'
class Chap6(_Card): num, title, question = '6', 'Making it fast', 'Can it run in polynomial time?'
class Chap7(_Card): num, title, question = '7', 'Status and recap', 'What is proved, and what is not?'


class Appendix(Narrated):
    """narrated appendix card before the derived-category proof."""
    def construct(self):
        end = self.say('app1')
        n = T('A', 64, GOLD); t = T('Appendix', 40, INK)
        g = VGroup(n, t).arrange(RIGHT, buff=0.5)
        line = Line(LEFT * 3, RIGHT * 3, color=WALL, stroke_width=2).next_to(g, DOWN, buff=0.35)
        q = T('Theorem M for every map, via the derived category', 30, MUTED).next_to(line, DOWN, buff=0.35)
        self.play(FadeIn(g, shift=0.2 * UP), Create(line), run_time=0.8)
        self.play(FadeIn(q), run_time=0.5)
        self.until(end, extra=0.5)
        self.play(FadeOut(VGroup(g, line, q)), run_time=0.6)
