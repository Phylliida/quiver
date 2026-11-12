"""Window-free decision pipeline and cheap NO filters.

filters(B) evaluates every cheap filter independently (for coverage statistics, part (c));
decide_w(B) runs them in order and then descents only at theta in G(sigma) (part (a)); a descent ending obtuse with
triangular Gram matrix at theta in G is a YES with m = 0 (Theorem W1); a class is rejected after n+1 distinct rational
theta in G with outcomes impossible at a generic theta at a seed order (stuck / zero / obtuse non-triangular).
"""
import sys, itertools, time
from fractions import Fraction
argv = list(sys.argv)
sys.path.insert(0, '/home/bepis/math/quiver-mutation'); sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/tools')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/window/code')
import tp_classes
sys.argv = argv
import mutation_acyclic as M
import mpmath as mp
from gset import ExactG, FloatG, exact_Cm_certifies
from candidates import candidates, det_int

def bad_triangle(B):
    n = len(B)
    for a, b, c in itertools.combinations(range(n), 3):
        x, y, z = B[a][b], B[b][c], B[c][a]
        if (x > 0 and y > 0 and z > 0) or (x < 0 and y < 0 and z < 0):
            x, y, z = abs(x), abs(y), abs(z)
            if min(x, y, z) >= 2 and x * x + y * y + z * z - x * y * z <= 4: return (a, b, c)
    return None

def sub(B, vs): return [[B[i][j] for j in vs] for i in vs]

def theta_targets(fg, K):
    """K distinct x-values (period units) spread over the good intervals."""
    ivs = fg.intervals; out = []
    if not ivs: return out
    per = max(1, (K + len(ivs) - 1) // len(ivs))
    for lo, hi in ivs:
        if lo == -mp.inf and hi == mp.inf: xs = [mp.mpf('0.37') + mp.mpf(j) / (per + 1) for j in range(per)]
        elif lo == -mp.inf: xs = [hi - mp.mpf(j + 1) / (per + 1) for j in range(per)]
        elif hi == mp.inf: xs = [lo + mp.mpf(j + 1) / (per + 1) for j in range(per)]
        else: xs = [lo + (hi - lo) * (j + 1) / (per + 1) for j in range(per)]
        out.extend(xs)
    return out[:max(K, len(ivs))]

def s_of_x(x, L, bits=48):
    v = mp.sqrt(mp.e ** (x * L)); return Fraction(int(mp.nint(v * 2 ** bits)), 2 ** bits)

def class_data(B):
    cls = [tuple(o) for o in tp_classes.classes(B)]
    return cls

def filters(B, sub_decide=None):
    """all cheap filters, evaluated independently. -> dict name -> bool (True = proves NO) or None (not applicable)."""
    n = len(B); out = {}
    cls = class_data(B); out['lam'] = not cls
    out['sub3'] = bad_triangle(B) is not None
    if sub_decide is not None and n >= 5:
        out['subn1'] = any(sub_decide(sub(B, vs)) == 'NO' for vs in itertools.combinations(range(n), n - 1)
                           if M.is_connected(sub(B, vs)))
    if not cls:
        for k in ('spec', 'markov', 'det', 'cox', 'G'): out[k] = None
        return out, cls
    ods = [M.ExactOrder(B, o) for o in cls]
    f = ods[0].f; Mv = n - f[n - 1]; out['M'] = Mv
    types = [od.type for od in ods]; out['types'] = types
    out['spec'] = all(t == 'none' for t in types)
    out['markov'] = Mv < n - 1
    d = det_int(B); out['det'] = d > (2 * Mv) ** (n / 2) if Mv > 0 else True
    if 'wild' in types:
        out['ncand'] = len(candidates(f)); out['cox'] = out['ncand'] == 0
        Gs = []
        for od in ods:
            if od.type != 'wild': Gs.append(False); continue
            eg = ExactG(od); Gs.append(eg.nonempty())
        out['Gs'] = Gs; out['G'] = (not any(Gs)) and ('unit' not in types)
    else:
        out['cox'] = None; out['G'] = None
    return out, cls

def class_descents(B, o, K=None, cap=5000, ecap=10 ** 80):
    """descents at K theta-values in G(o). -> ('YES', cert-info) | ('REJ', counts) | ('OPEN', counts) | ('NOG', None)."""
    n = len(B); K = K or (2 * n + 1)
    od = M.ExactOrder(B, o)
    if od.type != 'wild': return ('TYPE', od.type, [])
    fg = FloatG(od)
    if fg.degenerate or not fg.intervals: return ('NOG', None, [])
    outs = []; bad = 0
    for x in theta_targets(fg, K):
        s = s_of_x(x, fg.L)
        kind, G = M.descent(od, s, cap, ecap)
        tri = kind == 'obtuse' and M.acyclic_from_gamma(od.U, G) is not None
        outs.append((float(x), kind, tri))
        if tri:
            ok = exact_Cm_certifies(od, G, 0)
            return ('YES', dict(order=o, s=str(s), m=0, verified=ok), outs)
        if kind in ('stuck', 'zero') or kind == 'obtuse': bad += 1
        if bad >= n + 1: return ('REJ', bad, outs)
    return ('OPEN', bad, outs)

def decide_w(B, cap=5000):
    """-> (answer, reason, info). answer in YES/NO/UNKNOWN/UNIT (unit = finite type, not handled here)."""
    n = len(B)
    if M.is_acyclic(B): return 'YES', 'acyclic', None
    fl, cls = filters(B)
    for k in ('lam', 'sub3', 'spec', 'markov', 'det', 'cox', 'G'):
        if fl.get(k): return 'NO', k, fl
    if 'unit' in fl.get('types', []): return 'UNIT', 'finite-type branch', fl
    res = []
    for o, g in zip(cls, fl['Gs']):
        if not g: res.append(('NOG',)); continue
        r = class_descents(B, o, cap=cap)
        if r[0] == 'YES': return 'YES', 'm=0 certificate', dict(fl, cert=r[1], outs=r[2])
        res.append(r)
    if all(r[0] in ('NOG', 'REJ', 'TYPE') for r in res): return 'NO', 'rule', dict(fl, res=res)
    return 'UNKNOWN', 'open classes', dict(fl, res=res)

if __name__ == '__main__':
    u = tuple(int(x) for x in sys.argv[1].split(','))
    B = M.from_upper(u); t = time.time()
    a = decide_w(B); print(a[0], a[1], time.time() - t)
    if a[2]: print({k: v for k, v in a[2].items() if k != 'outs'})
