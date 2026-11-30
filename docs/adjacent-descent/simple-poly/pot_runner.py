"""Potential study: rerun every instance with per-macro potential logging (accel_descent potlog) under the base rule
(modes a, ab) and under variant rules (mode a): forward-only, inverse-only, Lovasz-type c = 1/2 and 3/4 (non-affine
moves must shrink the moved height by that factor; affine pairs always allowed, giving Euclid jumps).
At O+ (select) for all instances with lam+ pass, and also at the built order U' for families 3b and 5.
usage: pot_runner.py OUT_PREFIX workers   (reads data/fam*.jsonl, truth from data/res_*.jsonl)"""
import sys, json, os, glob, traceback, multiprocessing as mpr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import accel_descent as AD
from accel_descent import SL, M, mpmath
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data')
RULES = [('base', 'a', None), ('base', 'ab', None), ('fwd', 'a', ('fwd', None)), ('inv', 'a', ('inv', None)),
         ('lov12', 'a', ('both', (1, 2))), ('lov34', 'a', ('both', (3, 4))), ('fwd+lov12', 'a', ('fwd', (1, 2)))]
if os.environ.get('POT_RULES') == 'extra':
    RULES = [('fwdfirst', 'a', ('fwdfirst', None)), ('best', 'a', ('best', None))]
if os.environ.get('POT_RULES') == 'best':
    RULES = [('best', 'a', ('best', None))]


def J_precise(od):
    """J = psi U^-1 psi^T to ~30 significant digits: doubling precision until two values agree."""
    bc = AD.Beacon(od, 1); n = od.n; U = od.U; d = 100 + 2 * max(abs(x).bit_length() for r in U for x in r); prev = None
    while True:
        with mpmath.workdps(d):
            psi = bc.psi(d); x = [mpmath.mpf(0)] * n
            for i in range(n - 1, -1, -1): x[i] = psi[i] - mpmath.fsum(U[i][j] * x[j] for j in range(i + 1, n))
            J = mpmath.fsum(psi[i] * x[i] for i in range(n))
            if prev is not None and abs(J - prev) <= abs(J) * mpmath.mpf(10) ** -30: return +J
            prev = J
        d *= 2
        if d > 40000: return J


def runs_for(od, tag):
    out = []
    for name, mode, rule in RULES:
        try:
            bc = AD.Beacon(od, 1); e = AD.Engine(od.U, bc, mode, cap_time=30, rule=rule, potlog=True); o = e.run()
            J0 = J_precise(od); J1 = e.invariant_J()
            out.append(dict(at=tag, rule=name, mode=mode, out=o, macros=e.macros, plain=e.plain,
                            logJ=float(mpmath.log10(abs(J0))) if J0 != 0 else None, signJ=int(mpmath.sign(J0)),
                            Jrel=float(abs(J1 - J0) / abs(J0)) if J0 != 0 else None, pot=e.pot))
        except Exception:
            out.append(dict(at=tag, rule=name, mode=mode, out='ERROR', err=traceback.format_exc()[-300:]))
    return out


def task(ins):
    try:
        B = ins['B']; n = len(B); res = dict(id=ins['id'], family=ins['family'], n=n, X=ins['X'], truth=ins.get('truth'), runs=[])
        sel = SL.select(B)
        if sel.get('type') == 'wild' and sel.get('status') != 'nolambda' and sel['+']['status'] == 'pass':
            res['runs'] += runs_for(sel['+']['od'], 'O+')
        if 'U' in ins:
            od = M.ExactOrder(B, tuple(range(n)))
            if od.type == 'wild': res['runs'] += runs_for(od, 'U')
        return res
    except Exception:
        return dict(id=ins['id'], family=ins['family'], error=traceback.format_exc()[-400:])


def main():
    pref, W = sys.argv[1], int(sys.argv[2])
    truth = {}
    for f in glob.glob(os.path.join(D, 'res_*.jsonl')):
        for l in open(f):
            d = json.loads(l); t = d.get('truth') or (d.get('decide') if d.get('decide') in ('YES', 'NO') else None)
            truth[d['id']] = t
    for f in glob.glob(os.path.join(D, 'decide_long.jsonl')):
        for l in open(f):
            d = json.loads(l)
            if d['decide'] in ('YES', 'NO') and truth.get(d['id']) is None: truth[d['id']] = d['decide']
    todo = []
    for fam in ('fam1', 'fam2', 'fam3s', 'fam3b', 'fam4', 'fam5'):
        for l in open(os.path.join(D, fam + '.jsonl')):
            d = json.loads(l); d['truth'] = truth.get(d['id'], d.get('truth')); d['file'] = fam; todo.append(d)
    outs = {}
    with mpr.get_context('fork').Pool(W, maxtasksperchild=20) as pool:
        for r in pool.imap_unordered(task, todo, chunksize=2):
            fam = next(t['file'] for t in todo if t['id'] == r['id'])
            if fam not in outs: outs[fam] = open('%s_%s.jsonl' % (pref, fam), 'w')
            outs[fam].write(json.dumps(r) + '\n'); outs[fam].flush()


if __name__ == '__main__':
    main()
