"""E7: exhaustive test of Conjecture MH on a box of rank-n quivers.
Enumerate all connected quivers with |b_ij| <= R up to S_n x (global reversal), run decide_comb (fdecide); every input
answered 'NO*' (sublevel component exhausted, no acyclic quiver) is written to a file for an exact check with the Rust
solver: a Rust YES there is a counterexample to MH.  Answers YES (certified path) and NO (proved filter) need no check.
usage: python3 e7_box.py n R nproc out_prefix"""
import sys, json, itertools, time
from multiprocessing import Pool
from fk import *
from fdecide import decide_comb, components


def is_canon(q, n):
    rows = perms(n)
    for row in rows:
        c = tuple(s * q[p] for (p, s) in row)
        if c < q:
            return False
        c = tuple(-x for x in c)
        if c < q:
            return False
    return True


def gen_chunk(args):
    n, R, first = args
    m = n * (n - 1) // 2
    out = []
    for rest in itertools.product(range(-R, R + 1), repeat=m - 1):
        q = (first,) + rest
        if is_canon(q, n) and len(components(q, n)[0]) == 1:
            out.append(q)
    return out


def work(q):
    n = nverts(q)
    t = time.time()
    r = decide_comb(q, n, limit=10 ** 6, timeout=600)
    return q, r['answer'], r['reason'], r.get('visited'), round(time.time() - t, 3), is_fork(q, n)


def main():
    n, R, nproc, pre = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    with Pool(nproc) as P:
        qs = [q for ch in P.map(gen_chunk, [(n, R, f) for f in range(-R, R + 1)]) for q in ch]
        print('canonical connected quivers', len(qs), flush=True)
        cnt = {}
        vis = []
        with open(pre + '_all.jsonl', 'w') as f, open(pre + '_nostar.jsonl', 'w') as g:
            for q, a, why, v, sec, fk_ in P.imap_unordered(work, qs, chunksize=16):
                key = a if a != 'NO' else 'NO:' + why.split(' ')[0]
                cnt[key] = cnt.get(key, 0) + 1
                f.write(json.dumps(dict(u=q, ans=a, why=why, visited=v, sec=sec, fork=fk_)) + '\n')
                if a == 'NO*':
                    g.write(json.dumps(list(q)) + '\n')
                if v is not None:
                    vis.append((v, a))
    print(cnt)
    for a in ('YES', 'NO*'):
        vv = sorted(v for v, aa in vis if aa == a)
        if vv:
            print(a, 'visited median/90%/max', vv[len(vv) // 2], vv[int(len(vv) * .9)], vv[-1])


if __name__ == '__main__':
    main()
