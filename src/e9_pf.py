"""pass vs |Pf| statistics from flood dumps. args: R"""
import sys, re
from collections import Counter
R = int(sys.argv[1])
rows = []
for line in open(f'out_dump_R{R}.txt'):
    m = re.match(r'D (\d+) \(([-\d,]+)\) \(([-\d,]+)\)', line)
    p = int(m.group(1)); q = tuple(map(int, m.group(2).split(','))); w = tuple(map(int, m.group(3).split(',')))
    pf = abs(q[0]*q[5] - q[1]*q[4] + q[2]*q[3])
    rows.append((p, pf, q, w))
print('R', R, 'classes with pass>R:', len(rows))
diff = Counter(p - pf for p, pf, _, _ in rows)
print(' max pass-|Pf|:', max(diff), ' min:', min(diff))
top = sorted(rows, key=lambda t: -(t[0]-t[1]))[:6]
for p, pf, q, w in top: print('   pass', p, 'Pf', pf, 'diff', p-pf, q, w)
print(' Pf=0 classes: max pass', max([p for p, pf, _, _ in rows if pf == 0], default=None),
      ' count', sum(1 for p, pf, _, _ in rows if pf == 0))
# max pass as function of |Pf| buckets
byp = {}
for p, pf, q, w in rows: byp[pf] = max(byp.get(pf, 0), p)
print(' max pass by |Pf| (first 40):', sorted(byp.items())[:40])
big = sorted(rows, key=lambda t: -t[0])[:6]
for p, pf, q, w in big: print('   top pass', p, 'Pf', pf, q)
