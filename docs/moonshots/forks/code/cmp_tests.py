"""Compare the combinatorial decider (fdecide.decide) with stored exact answers (tools/data/*.jsonl, field 'u', 'answer').
Each case runs in a worker with a timeout.  YES paths are re-applied and checked to end acyclic.
usage: python3 cmp_tests.py file.jsonl timeout nproc [limit]"""
import sys, json, time
from multiprocessing import Pool
import multiprocessing as mp
from fk import *
from fdecide import decide, components


def run(args):
    u, tmo, limit = args
    q = tuple(u)
    n = nverts(q)
    t = time.time()
    a, res = decide(q, n, limit=limit, timeout=tmo)
    dt = time.time() - t
    ok = True
    comps, A = components(q, n)
    for r in res:
        if r['answer'] == 'YES':
            cc = r['vertices']
            x = tuple(A[i][j] for ii, i in enumerate(cc) for j in cc[ii + 1:])
            x = mutate_seq(x, r['path'], len(cc))
            ok = ok and is_acyclic(x, len(cc))
    info = [(r['answer'], r['reason'], r.get('visited'), r.get('depth'), len(r.get('path', [])) if r['answer'] == 'YES' else None)
            for r in res]
    return dict(u=u, ans=a, sec=dt, pathok=ok, info=info)


def main():
    f, tmo, nproc = sys.argv[1], float(sys.argv[2]), int(sys.argv[3])
    limit = int(sys.argv[4]) if len(sys.argv) > 4 else 2 * 10 ** 6
    rows = [json.loads(l) for l in open(f)]
    truth = {tuple(r['u']): r.get('answer') for r in rows}
    stats = {}
    out = []
    with Pool(nproc) as P:
        for r in P.imap_unordered(run, [(rr['u'], tmo, limit) for rr in rows]):
            tr = truth[tuple(r['u'])]
            key = (tr, r['ans'])
            stats[key] = stats.get(key, 0) + 1
            out.append((r, tr))
            if not r['pathok']:
                print('BAD PATH', r)
            if (tr == 'YES' and r['ans'] in ('NO', 'NO*')) or (tr == 'NO' and r['ans'] == 'YES'):
                print('MISMATCH', tr, r)
    tot = sum(r['sec'] for r, _ in out)
    mx = max(out, key=lambda z: z[0]['sec'])
    print(f, 'truth->comb counts', stats, 'total %.2fs max %.2fs at %s' % (tot, mx[0]['sec'], mx[0]['u']))
    vis = sorted((r['info'][0][2] or 0) for r, _ in out)
    print('visited median/max', vis[len(vis) // 2], vis[-1])


if __name__ == '__main__':
    main()
