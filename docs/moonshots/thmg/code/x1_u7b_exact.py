"""x1: exact reproduction of the u7b counterexample to fact (d) (ug/out/u7b_example.txt) and exact check of
Lemma D' on it. The quiver B and the grid value s are taken from u7b; the float run used the top-reduction rule of
accel/code/accelr.py:reduce_top ('minh': fire the least-height sigma with positive pairing, stop before a case-2
firing). We run exact ACCEL-R with rule 'minh' (as u7b) and with the SLP (rule 'slp'), print the top-level call
trace, and check: consecutive episodes occur (fact (d) false), and every directly-followed episode has
h_end < h_start / 2 (Lemma D'). -> out/x1_u7b_exact.txt"""
import sys, json
from fractions import Fraction
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/thmg/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/accel/code')
import xaccelr as XA, alib
import mutation_acyclic as M

ex = json.loads(open('/home/bepis/math/quiver-mutation/docs/moonshots/ug/out/u7b_example.txt').readline())
B = ex['B']; s_u7b = Fraction(ex['s'])
od, why = alib.select_od(B)
out = []
def pr(*a):
    line = ' '.join(str(x) for x in a); print(line); out.append(line)
pr('B =', B, '; selected order', od.order, why)
pr('grid values:', [str(x) for x in od.grid()[1:]])
pr('u7b s is a grid value:', s_u7b in od.grid())
for s in [s_u7b] + od.grid()[1:]:
    for rule in ('minh', 'slp'):
        try:
            ar = XA.XAccelR(od, s, rule=rule, trace=True, check=True).run()
        except XA.Zero:
            pr('s =', s, rule, 'zero height (non-generic)'); continue
        kind, G = XA.run_plain(od, s)
        pr('s = %s  rule = %s  end = plain descent end: %s  T=%s E=%s D=%s macros=%d maxrun=%d' % (
            s if s != s_u7b else 'u7b', rule, XA.same_end(ar.st.G, G), ar.T, ar.E, ar.D, ar.macros, ar.maxrun))
        for d in ar.dprime:
            pr('   directly-followed episode at level %d: h_end < h_start/2 exactly: %s (ratio %.4f), finer check: %s' % d)
        if s == s_u7b or ar.maxrun >= 2:
            for t in ar.trace:
                if t[1] == 0: pr('     ', t[:6] if t[0] == 'episode' else t)
open('/home/bepis/math/quiver-mutation/docs/moonshots/thmg/out/x1_u7b_exact.txt', 'w').write('\n'.join(out) + '\n')
