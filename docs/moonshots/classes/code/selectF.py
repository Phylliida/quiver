"""(c) polynomial-time candidate for SIGNPASS without enumerating Lambda(B)/~ :
iterate  O -> O_G  (cut form, G = positive set of the sign vector of lam_+^O or lam_-^O, or its complement),
using potentials computed by BFS (no class enumeration).  Stops at a fixed point (= sign-passing class).
Experiment: from the start class O0 (= class of find_lambda) and, for small classes, from every class."""
import sys, json, signal
ARGS = sys.argv[1:]
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/classes/code'); sys.path.insert(0, '/home/bepis/math/quiver-mutation')
from signpass import *
from transport import orient, lin_ext

def potential(B, O0, O):
    n = len(B); k = {0: 0}; st = [0]
    while st:
        x = st.pop()
        for y in range(n):
            if not B[x][y]: continue
            if (x, y) in O0: d = 0 if (x, y) in O else 1; ky = k[x] - d
            else: d = 0 if (y, x) in O else 1; ky = k[x] + d
            if y in k:
                if k[y] != ky: return None
            else: k[y] = ky; st.append(y)
    if len(k) < n: return None
    return tuple(k[x] for x in range(n))

def cutform(B, G):
    n = len(B); O = set()
    for u in range(n):
        for v in range(n):
            if B[u][v] > 0: O.add((v, u) if (u not in G and v in G) else (u, v))
    return frozenset(O)

def iterate(B, O0, Ostart, z0, r, maxit=50):
    n = len(B); O = Ostart; seen = []
    for it in range(maxit):
        k = potential(B, O0, O); eps = signs(B, O, k, z0, r)
        if violations(B, O, eps) == 0: return O, it, 'fixed'
        if O in seen: return O, it, 'cycle'
        seen.append(O)
        G = {x for x in range(n) if eps[x] > 0}
        cands = [Oc for Oc in (cutform(B, G), cutform(B, set(range(n)) - G)) if potential(B, O0, Oc) is not None]
        if not cands: return O, it, 'nocand'
        O = cands[0] if (len(cands) == 1 or cands[0] not in seen) else cands[1]
    return O, maxit, 'maxit'

def analyse(B, all_starts_max=300):
    n = len(B); lam0 = find_lambda(B)
    if lam0 is None: return dict(empty=True)
    O0 = orient(B, lam0); lam_ref = lin_ext(n, O0)
    od = M.ExactOrder(B, lam_ref)
    if od.type != 'wild': return dict(type=od.type)
    Z = zvectors(B, lam_ref, od)
    out = dict(n=n)
    for tag in '+-':
        z0, r = Z[tag]
        O, it, why = iterate(B, O0, O0, z0, r)
        out[tag] = dict(from0=why, steps0=it)
    cls = flip_class(B, lam0, max_classes=all_starts_max + 1)
    out['classes'] = len(cls) if len(cls) <= all_starts_max else '>%d' % all_starts_max
    if len(cls) <= all_starts_max:
        for tag in '+-':
            z0, r = Z[tag]; res = [iterate(B, O0, c['O'], z0, r) for c in cls]
            sp = {c['O'] for c in cls if violations(B, c['O'], signs(B, c['O'], c['k'], z0, r)) == 0}
            out[tag].update(nsp=len(sp), basin=sum(1 for O, it, why in res if why == 'fixed'),
                            maxsteps=max([it for O, it, why in res if why == 'fixed'] or [None]))
        out['either_from0'] = out['+']['from0'] == 'fixed' or out['-']['from0'] == 'fixed'
        out['either_all'] = all(a[2] == 'fixed' or b[2] == 'fixed' for a, b in zip(
            [iterate(B, O0, c['O'], *Z['+']) for c in cls], [iterate(B, O0, c['O'], *Z['-']) for c in cls]))
    else:
        out['either_from0'] = out['+']['from0'] == 'fixed' or out['-']['from0'] == 'fixed'
    return out

def work(args):
    name, B = args
    def h(*a): raise TimeoutError()
    signal.signal(signal.SIGALRM, h); signal.alarm(900)
    try: r = analyse(B)
    except TimeoutError: r = dict(timeout=True)
    except Exception as e: r = dict(error=repr(e)[:300])
    signal.alarm(0); r['name'] = name; r['u'] = M.upper(B); return r

if __name__ == '__main__':
    jobs = jobs_all()
    nproc = int(ARGS[0]) if ARGS else 2
    agg = {}
    with Pool(nproc) as pool:
        for r in pool.imap_unordered(work, jobs, chunksize=1):
            print(json.dumps(r, default=str), flush=True)
            if 'either_from0' not in r: continue
            a = agg.setdefault(r['name'], dict(cases=0, from0_plus=0, from0_minus=0, either_from0=0, either_all=0, all_known=0, maxsteps=0))
            a['cases'] += 1; a['from0_plus'] += r['+']['from0'] == 'fixed'; a['from0_minus'] += r['-']['from0'] == 'fixed'
            a['either_from0'] += r['either_from0']
            if 'either_all' in r: a['all_known'] += 1; a['either_all'] += r['either_all']
            a['maxsteps'] = max(a['maxsteps'], max(r[t]['steps0'] for t in '+-'))
    for k, a in sorted(agg.items()): print('AGG', k, a, flush=True)
