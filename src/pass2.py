import sys
sys.path.insert(0, 'src')
from qm import *
def pass_between(a, b, n, cap, unlabeled=True):
    d = minimax(a, n, cap, unlabeled=unlabeled)
    kb = canon(b, n) if unlabeled else b
    return d.get(kb), len(d)
if __name__ == '__main__':
    for (s, t) in [(2, 2), (3, 3), (4, 3), (5, 5), (6, 7)]:
        a = (1, -1, s * t, 1 + t, -s, 0)
        b = (1, 1, -(s * t + s), -t, s, 0)
        cap = 4 * max(height(a), height(b))
        p, sz = pass_between(a, b, 4, cap)
        pl, szl = pass_between(a, b, 4, cap, unlabeled=False)
        print('s,t', s, t, 'h(a),h(b)', height(a), height(b), 'pass unl', p, 'pass lab', pl, 'explored', sz, szl)
