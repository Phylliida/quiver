import sys
sys.path.insert(0, 'src')
from qm import *
from pass2 import pass_between
for (s, t) in [(8, 8), (10, 10), (10, 3), (3, 10), (15, 15), (20, 20), (30, 30), (40, 7)]:
    a = (1, -1, s * t, 1 + t, -s, 0)
    b = (1, 1, -(s * t + s), -t, s, 0)
    H = max(height(a), height(b))
    p, sz = pass_between(a, b, 4, 2 * H + 10)
    print('s,t', s, t, 'h(a),h(b)', height(a), height(b), 'pass unl', p, 'excess', (p - H) if p else None, 'explored', sz)
