"""Compare Perron selection with the solver's G-pruning (orders='auto').
Per instance (each part under its own alarm):
  sel:   time of lambda_from_basis + select (exact Perron rule), statuses;
  prune: time of M.lambda_classes + ExactOrder + g_set_nonempty at every class; number of classes, survivors;
         whether O^+ is among the survivors;
  dsel:  decide_select answer and time;
  auto:  M.decide(B) answer, reason and time (optional, flag 'auto').
Usage: python compare_auto.py SET nproc timeout [auto]
SET: tails7_12 | rand6_9 | validate | classes
"""
import sys, json, signal, time, random, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/select/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/classes/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
from select_lib import *
from decide_select import decide_select

class TO(Exception): pass
def _h(*a): raise TO()

def timed(f, T):
    signal.signal(signal.SIGALRM, _h); signal.alarm(int(T)); t = time.time()
    try: r = f(); ok = True
    except TO: r = None; ok = False
    finally: signal.alarm(0)
    return r, round(time.time() - t, 3), ok

def tail_quiver(tri, t, orient_bits):
    """cyclic triangle 0->1->2->0 with weights tri=(b01,b12,b20) and a pendant path 2 - 3 - ... - (2+t);
    orient_bits[i] = 0: (2+i) -> (3+i), 1: reverse."""
    n = 3 + t; B = [[0] * n for _ in range(n)]
    a, b, c = tri
    B[0][1], B[1][0] = a, -a; B[1][2], B[2][1] = b, -b; B[2][0], B[0][2] = c, -c
    for i in range(t):
        x, y = 2 + i, 3 + i
        if orient_bits[i]: x, y = y, x
        B[x][y], B[y][x] = 1, -1
    return B

def rand_yes(n, wmax, nmut, seed):
    rnd = random.Random(seed)
    while True:
        B = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if rnd.random() < 0.6:
                    w = rnd.randint(1, wmax); B[i][j], B[j][i] = w, -w
        if M.is_connected(B): break
    for _ in range(nmut): B = M.mutate(B, rnd.randrange(n))
    return B

def rand_any(n, wmax, density, seed):
    rnd = random.Random(seed)
    while True:
        B = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if rnd.random() < density:
                    w = rnd.choice([x for x in range(-wmax, wmax + 1) if x]); B[i][j], B[j][i] = w, -w
        if M.is_connected(B) and not M.is_acyclic(B): return B

def jobs(name):
    out = []
    if name == 'tails7_12':
        for tri in [(1, 2, 2), (2, 2, 1)]:
            for t in range(7, 13):
                for o in [(0,) * t, (1,) * t, tuple(i % 2 for i in range(t))]:
                    out.append(('tail%d_%s' % (t, ''.join(map(str, tri))), tail_quiver(tri, t, o)))
    elif name == 'rand6_9':
        for n in (6, 7, 8, 9):
            for i in range(12): out.append(('randyes%d' % n, rand_yes(n, 2, 2 * n, 77000 * n + i)))
            for i in range(12): out.append(('randany%d' % n, rand_any(n, 2, 0.5, 88000 * n + i)))
    elif name == 'validate':
        for l in open('/home/bepis/math/quiver-mutation/docs/moonshots/integration/validate_auto_results.jsonl'):
            r = json.loads(l); B = M.from_upper(tuple(r['u']))
            out.append(('validate_' + r['ref'], B))
    return out

def analyse(name, B, T, do_auto):
    n = len(B); r = dict(name=name, n=n, u=M.upper(B))
    comps = M.components(B)
    conn = len(comps) == 1 and not M.is_acyclic(B) and n >= 3
    r['conn'] = conn
    if conn:
        def fsel():
            lam0 = lambda_from_basis(B)
            if lam0 is None: return dict(st='nolambda')
            s = select(B, lam0)
            if s['type'] != 'wild': return dict(st=s['type'])
            return dict(st='wild', plus=s['+']['status'], minus=s['-']['status'],
                        Oplus=sorted(s['+'].get('O', [])) if s['+'].get('O') else None)
        sel, t, ok = timed(fsel, T); r['sel'] = sel; r['t_sel'] = t if ok else 'TO'
        def fprune():
            cls = M.lambda_classes(B); surv = []; types = {}
            for o in cls:
                od = M.ExactOrder(B, o); types[od.type] = types.get(od.type, 0) + 1
                if od.type == 'wild' and M.g_set_nonempty(od): surv.append(sorted(orient(B, o)))
            return dict(classes=len(cls), types=types, survivors=len(surv), surv=surv)
        pr, t, ok = timed(fprune, T); r['t_prune'] = t if ok else 'TO'
        if pr:
            r['classes'] = pr['classes']; r['survivors'] = pr['survivors']; r['types'] = pr['types']
            if sel and sel.get('Oplus') is not None: r['Oplus_survives'] = sel['Oplus'] in pr['surv']
    ds, t, ok = timed(lambda: decide_select(B), T); r['t_dsel'] = t if ok else 'TO'
    if ds: r['dsel'] = ds[0]; r['dsel_why'] = [w for w, s in ds[1]]
    if do_auto:
        au, t, ok = timed(lambda: M.decide(B), T); r['t_auto'] = t if ok else 'TO'
        if au: r['auto'] = au.answer; r['auto_why'] = au.reason[:80]; r['auto_stats'] = au.stats
    return r

def work(args):
    name, B, T, do_auto = args
    try: return analyse(name, B, T, do_auto)
    except Exception as e:
        import traceback
        return dict(name=name, u=M.upper(B), error=repr(e)[:300], tb=traceback.format_exc()[-800:])

if __name__ == '__main__':
    from multiprocessing import Pool
    setname = sys.argv[1]; nproc = int(sys.argv[2]); T = float(sys.argv[3]); do_auto = len(sys.argv) > 4
    J = [(nm, B, T, do_auto) for nm, B in jobs(setname)]
    with Pool(nproc) as pool:
        for r in pool.imap_unordered(work, J, chunksize=1):
            r.pop('surv', None)
            print(json.dumps(r, default=str), flush=True)
