"""T4b: test Conjecture P (S-T sorted orders are linearisations of proper cyclic orders) on YES instances."""
import sys, random, time
sys.path.insert(0, 'src')
from e19_decide import *
import coq
from multiprocessing import Pool

def st_sorted(o, eps):
    return tuple([o[k] for k in range(len(o)) if eps[k] == 1] + [o[k] for k in range(len(o)) if eps[k] == -1])

def work(args):
    B0, B, n = args
    q = tuple_from_mat(B); po = coq.proper_orders(q, n); rot = set()
    for p in po:
        for r in range(n): rot.add(tuple(p[r:] + p[:r]))
    ncert = 0; cert_sorted_bad = 0; npat = 0; pat_sorted_bad = 0; good_in_rot = 0; good = 0; good_sorted_in_rot = 0
    for o in itertools.permutations(range(n)):
        r = analyse_order(B, o, always_descend=True)
        if r['type'] != 'wild': continue
        if r['cert']:
            ncert += 1
            if st_sorted(o, r['cert'][2]) not in rot: cert_sorted_bad += 1
        tri = any(x[0] == 'tri' for x in r['out'])
        for p in r['sign']:
            npat += 1
            if st_sorted(o, p[2]) not in rot: pat_sorted_bad += 1
        if r['sign'] and tri and r['cert']:
            good += 1; good_in_rot += o in rot
            good_sorted_in_rot += any(st_sorted(o, p[2]) in rot for p in r['sign'])
    return (q, len(po), len(rot), ncert, cert_sorted_bad, npat, pat_sorted_bad, good, good_in_rot, good_sorted_in_rot)

if __name__ == '__main__':
    n = int(sys.argv[1]); N = int(sys.argv[2]); seed = int(sys.argv[3]); procs = int(sys.argv[4]) if len(sys.argv) > 4 else 48
    rnd = random.Random(seed); jobs = []
    while len(jobs) < N:
        B0 = rand_acyclic(n, rnd.choice([1, 2, 3]), rnd)
        U = companion(B0, list(range(n)))
        if spectral(U)[0] != 'wild': continue
        B = B0; last = -1
        for _ in range(rnd.randint(2, 10)):
            k = rnd.choice([x for x in range(n) if x != last]); B = mutate(B, k); last = k
        if max(abs(x) for r in B for x in r) > 10**7: continue
        jobs.append((B0, B, n))
    with Pool(procs) as pool: res = pool.map(work, jobs, chunksize=1)
    agg = [0]*8
    for r in res:
        for i in range(8): agg[i] += r[2+i] if i else 0
        if r[4] or r[6] or r[8] == 0 or r[9] == 0: print('FLAG', r)
    print('SUMMARY n', n, 'N', len(res), 'ncert', sum(r[3] for r in res), 'cert_sorted_not_proper', sum(r[4] for r in res),
          'npat', sum(r[5] for r in res), 'pat_sorted_not_proper', sum(r[6] for r in res),
          'instances with a good order in rot', sum(r[8] > 0 for r in res), 'with good sorted in rot', sum(r[9] > 0 for r in res), 'of', len(res))
