import sys; sys.path.insert(0, '.')
from adjrun import *
U1 = [[1,-3,3,-1],[0,1,0,-4],[0,0,1,-4],[0,0,0,1]]
for sv in ('0.6015461', '0.60154610', '0.6015'):
    res, st, first, hist, C = run(U1, s=mpf(sv), cap=120, dps=80, rules=('pair','ts','icc'))
    print('s =', sv, res, st, first)
    for st_, mg, hmin, hmax in hist[::10]: print('   step %4d  max|G| %s  hmin %.3e  hmax %.3e' % (st_, mg, float(hmin), float(hmax)))
