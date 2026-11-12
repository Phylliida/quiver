"""Exact check of the Perron selection theorem and of the certifying-class chain prediction.
For each instance:
  * select(B) (Perron rule from the base class of lambda_from_basis);
  * all classes (M.lambda_classes), exact lambda_+- sign tests and G != empty (M.g_set_nonempty) at each class;
  * compare: {lambda_+ passing} == {O^+}, {lambda_- passing} == {O^-}, {G != empty} == predicted chain,
    O^- == O^+ (+) cut(V_tr).
Usage: python exact_check.py SET [nproc] [max_classes]   SET in classes|r4b3all|rand5no|...
"""
import sys, json, signal, time, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/select/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/classes/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
from select_lib import *

def analyse(B, max_classes=400):
    n = len(B); t0 = time.time()
    sel = select(B)
    out = dict(n=n)
    if sel.get('status') == 'nolambda': out['status'] = 'nolambda'; return out
    out['type'] = sel['type']
    if sel['type'] != 'wild': return out
    for tag in '+-': out['sel' + tag] = sel[tag]['status']
    out['t_select'] = round(time.time() - t0, 3)
    cls = M.lambda_classes(B)
    out['classes'] = len(cls)
    if len(cls) > max_classes: return out
    Oset = {orient(B, o): o for o in cls}
    # the base orientation must be in Lambda(B)'s class set
    out['base_in_lambda'] = sel['O0'] in Oset
    P = {'+': set(), '-': set()}; Gne = set()
    for O, o in Oset.items():
        od = M.ExactOrder(B, o)
        if od.type != 'wild': continue
        for tag in '+-':
            if lam_pass(od, tag): P[tag].add(O)
        if M.g_set_nonempty(od): Gne.add(O)
    for tag in '+-':
        out['npass' + tag] = len(P[tag])
        out['match' + tag] = (sel[tag].get('O') in P[tag]) and len(P[tag]) == 1
    out['nG'] = len(Gne)
    if sel['+']['status'] == 'pass':
        pred, Vtr, groups = predicted_certifying(B, sel['+']['od'], sel['+']['O'])
        out['Vtr'] = len(Vtr); out['groups'] = len(groups)
        out['chain_match'] = set(pred) == Gne
        out['chain_subset'] = set(pred) <= Gne
        out['Ominus_is_cut'] = (sel['-'].get('O') == pred[-1])
    out['t'] = round(time.time() - t0, 2)
    return out

def work(args):
    name, B = args
    def h(*a): raise TimeoutError()
    signal.signal(signal.SIGALRM, h); signal.alarm(int(TIMEOUT))
    try: r = analyse(B, MAXC)
    except TimeoutError: r = dict(timeout=True)
    except Exception as e:
        import traceback; r = dict(error=repr(e)[:300], tb=traceback.format_exc()[-600:])
    signal.alarm(0); r['name'] = name; r['u'] = M.upper(B); return r

def jobs(setname):
    D = '/home/bepis/math/quiver-mutation/docs/moonshots/tools/data/'
    if setname == 'classes':
        from signpass import jobs_all
        return jobs_all()
    if setname in ('selftest', 'r4b2', 'r4b3', 'disc'):
        out = []
        for l in open(D + 'py_%s.jsonl' % setname):
            r = json.loads(l); B = M.from_upper(tuple(r['u']))
            if M.is_connected(B) and not M.is_acyclic(B) and len(B) >= 3: out.append((setname + '_' + r['answer'], B))
        return out
    if setname == 'validate':
        out = []
        for l in open('/home/bepis/math/quiver-mutation/docs/moonshots/integration/validate_auto_results.jsonl'):
            r = json.loads(l)
            u = r.get('u') or r.get('upper')
            if u is None: continue
            B = M.from_upper(tuple(u))
            if M.is_connected(B) and not M.is_acyclic(B) and len(B) >= 3: out.append(('validate_' + str(r.get('ref', '?')), B))
        return out
    if setname in ('tails7_12', 'rand6_9'):
        import compare_auto
        J = compare_auto.jobs(setname)
        if setname == 'tails7_12': J = [(nm, B) for nm, B in J if len(B) <= 12]
        return J
    raise ValueError(setname)

if __name__ == '__main__':
    from multiprocessing import Pool
    setname = sys.argv[1]; nproc = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    MAXC = int(sys.argv[3]) if len(sys.argv) > 3 else 400
    TIMEOUT = float(sys.argv[4]) if len(sys.argv) > 4 else 600
    J = jobs(setname)
    agg = {}
    with Pool(nproc) as pool:
        for r in pool.imap_unordered(work, J, chunksize=1):
            print(json.dumps(r, default=str), flush=True)
            a = agg.setdefault(r['name'], {})
            a['cases'] = a.get('cases', 0) + 1
            for k in ('sel+', 'sel-', 'match+', 'match-', 'chain_match', 'chain_subset', 'Ominus_is_cut', 'base_in_lambda', 'timeout', 'error', 'type', 'status'):
                if k in r:
                    kk = '%s=%s' % (k, r[k]); a[kk] = a.get(kk, 0) + 1
    for k, a in sorted(agg.items()): print('AGG', k, json.dumps(a, sort_keys=True), flush=True)
