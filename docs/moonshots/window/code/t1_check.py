"""T1: check  Certify(U,Gamma,m) <=> s^2 rho^{2m} in G(sigma)  exactly, at every order of Lambda(B) classes (or all
orders for n<=4), every grid s, m in [-W, W], on quivers from a jsonl file (field u) or random seeds.
usage: python3 t1_check.py FILE [W] [maxrec]"""
import sys, json, time, itertools
argv = list(sys.argv)
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/tools')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/window/code')
import tp_classes
sys.argv = argv
import mutation_acyclic as M
from gset import ExactG, exact_Cm_certifies

def check_B(B, W=6, all_orders=False, cap=3000):
    n = len(B); stats = dict(orders=0, wild=0, desc=0, tri=0, tests=0, agree=0, disagree=0, noncoh=0, deg=0, Gne=0)
    ords = list(itertools.permutations(range(n))) if all_orders else [tuple(o) for o in tp_classes.classes(B)]
    bad = []
    for o in ords:
        stats['orders'] += 1
        od = M.ExactOrder(B, o)
        if od.type != 'wild': continue
        stats['wild'] += 1
        eg = ExactG(od)
        if eg.degenerate: stats['deg'] += 1; continue
        if eg.nonempty(): stats['Gne'] += 1
        for s in od.grid():
            kind, G = M.descent(od, s, cap, 10 ** 40); stats['desc'] += 1
            if kind != 'obtuse' or M.acyclic_from_gamma(od.U, G) is None: continue
            stats['tri'] += 1
            for m in range(-W, W + 1):
                a = exact_Cm_certifies(od, G, m); b = eg.certifies(s * s, m)
                stats['tests'] += 1
                if a is None: stats['noncoh'] += 1
                if a == b: stats['agree'] += 1
                else: stats['disagree'] += 1; bad.append((o, str(s), m, a, b))
    return stats, bad

if __name__ == '__main__':
    f = sys.argv[1]; W = int(sys.argv[2]) if len(sys.argv) > 2 else 6; mx = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 9
    tot = {}; t0 = time.time(); cnt = 0
    for line in open(f):
        rec = json.loads(line); u = rec['u'] if isinstance(rec, dict) else rec
        B = M.from_upper(tuple(u))
        if len(M.components(B)) > 1 or M.is_acyclic(B): continue
        if isinstance(rec, dict) and rec.get('answer') != 'YES': continue
        cnt += 1
        if cnt > mx: break
        st, bad = check_B(B, W, all_orders=(len(B) <= 4))
        for k, v in st.items(): tot[k] = tot.get(k, 0) + v
        if bad: print('BAD', u, bad[:3], flush=True)
    print('records', cnt, tot, 'time', round(time.time() - t0, 1))
