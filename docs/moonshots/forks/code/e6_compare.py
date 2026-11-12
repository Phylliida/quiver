"""E6: compare the combinatorial decider (fdecide) with the Rust spectral solver on generated test sets.
Sets: 'rand' = random quivers, entries uniform in [-R, R] (mostly NO); 'walk' = random walks of length L from random acyclic seeds
(YES by construction).  Rust is run per case (subprocess, timeout).  Output JSON lines with both answers and times.
usage: python3 e6_compare.py set n R L count seed tmo nproc out.jsonl"""
import sys, json, random, subprocess, time
from multiprocessing import Pool
from fk import *
from fdecide import decide, components

RUST = '/home/bepis/math/quiver-mutation/rust/dist/mutation-acyclic'


def rust(q, tmo):
    t = time.time()
    try:
        out = subprocess.run([RUST, '--upper=' + ','.join(map(str, q)), '--json'], capture_output=True, text=True, timeout=tmo)
        d = json.loads(out.stdout)
        return d['answer'], time.time() - t
    except subprocess.TimeoutExpired:
        return 'TIMEOUT', tmo
    except Exception as e:
        return 'ERR:' + str(e)[:50], time.time() - t


def job(args):
    q, tmo, truth = args
    n = nverts(q)
    t = time.time()
    a, res = decide(q, n, limit=2 * 10 ** 6, timeout=tmo)
    tc = time.time() - t
    ra, tr = rust(q, tmo)
    return dict(q=q, truth=truth, comb=a, comb_sec=round(tc, 4), rust=ra, rust_sec=round(tr, 4),
                visited=sum(r.get('visited', 0) or 0 for r in res), reasons=[r['reason'] for r in res])


def main():
    kind, n, R, L, count, seed, tmo, nproc, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), \
        int(sys.argv[5]), int(sys.argv[6]), float(sys.argv[7]), int(sys.argv[8]), sys.argv[9]
    rng = random.Random(seed)
    m = n * (n - 1) // 2
    cases = []
    while len(cases) < count:
        if kind == 'rand':
            q = tuple(rng.randint(-R, R) for _ in range(m))
            if len(components(q, n)[0]) != 1:
                continue
            cases.append((q, tmo, None))
        else:
            q = random_acyclic(n, R, rng, pzero=rng.choice([0, 0.2, 0.4]), lo=rng.choice([0, 1]))
            if len(components(q, n)[0]) != 1:
                continue
            last = None
            for _ in range(L):
                k = rng.randrange(n)
                if k == last:
                    continue
                q2 = mutate(q, k, n)
                if M(q2) > 10 ** 4:
                    break
                q = q2; last = k
            cases.append((q, tmo, 'YES'))
    stats = {}
    with Pool(nproc) as P, open(out, 'w') as f:
        for r in P.imap_unordered(job, cases, chunksize=1):
            f.write(json.dumps(r) + '\n'); f.flush()
            key = (r['truth'], r['rust'], r['comb'])
            stats[key] = stats.get(key, 0) + 1
            if (r['rust'] == 'YES' and r['comb'] in ('NO', 'NO*')) or (r['rust'] == 'NO' and r['comb'] == 'YES'):
                print('DISAGREE', r, flush=True)
    print(stats)


if __name__ == '__main__':
    main()
