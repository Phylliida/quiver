"""E9: sampled test of Conjecture MH: random connected quivers with |b_ij| <= R (uniform entries), decide_comb;
each 'NO*' input is checked with the Rust solver (subprocess, timeout); Rust YES on a NO* input = MH counterexample.
usage: python3 e9_sample.py n R count seed nproc rust_timeout out.jsonl"""
import sys, json, random, subprocess, time
from multiprocessing import Pool
from fk import *
from fdecide import decide_comb, components

RUST = '/home/bepis/math/quiver-mutation/rust/dist/mutation-acyclic'


def rust(q, tmo):
    try:
        out = subprocess.run([RUST, '--upper=' + ','.join(map(str, q)), '--json'], capture_output=True, text=True, timeout=tmo)
        return json.loads(out.stdout)['answer']
    except subprocess.TimeoutExpired:
        return 'TIMEOUT'


def job(args):
    q, tmo = args
    n = nverts(q)
    t = time.time()
    r = decide_comb(q, n, limit=10 ** 6, timeout=600)
    dt = time.time() - t
    ra = rust(q, tmo) if r['answer'] in ('NO*', 'UNKNOWN') else None
    return dict(u=q, comb=r['answer'], why=r['reason'], visited=r.get('visited'), sec=round(dt, 4), rust=ra)


def main():
    n, R, count, seed, nproc, tmo, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), \
        int(sys.argv[5]), float(sys.argv[6]), sys.argv[7]
    rng = random.Random(seed)
    m = n * (n - 1) // 2
    cases = []
    while len(cases) < count:
        q = tuple(rng.randint(-R, R) for _ in range(m))
        if len(components(q, n)[0]) == 1:
            cases.append((q, tmo))
    cnt = {}
    with Pool(nproc) as P, open(out, 'w') as f:
        for r in P.imap_unordered(job, cases, chunksize=8):
            f.write(json.dumps(r) + '\n'); f.flush()
            key = (r['comb'], r['rust'])
            cnt[key] = cnt.get(key, 0) + 1
            if r['rust'] == 'YES':
                print('MH COUNTEREXAMPLE', r, flush=True)
    print(cnt)


if __name__ == '__main__':
    main()
