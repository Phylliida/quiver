"""E3: test Conjecture MH on mutation-acyclic inputs produced by random walks from random acyclic seeds.
A 'NO*' answer of decide_comb on such an input is a COUNTEREXAMPLE to MH (the input is mutation-acyclic by construction).
Each JSON line: n, R, L, seed (acyclic), walk, input q, answer, visited, depth (unfork steps), pathlen, M(q), M(root).
usage: python3 e3_mh.py n_list R_list L_list per seed nproc limit out.jsonl
  e.g. python3 e3_mh.py 4,5,6 2,3,5 5,10,20 50 1 8 200000 ../out/e3.jsonl"""
import sys, json, random, time, os
FORKLESS = os.environ.get('FORKLESS') == '1'
MCAP = int(os.environ.get('MCAP', str(10 ** 6)))
from multiprocessing import Pool
from fk import *
from fdecide import decide_comb, components


def connected(q, n):
    return len(components(q, n)[0]) == 1


def job(args):
    n, R, L, s, limit = args
    rng = random.Random(s)
    while True:
        pz = rng.choice([0.0, 0.2, 0.4])
        lo = rng.choice([0, 1, 2])
        seed = random_acyclic(n, R, rng, pzero=pz, lo=lo)
        if connected(seed, n):
            break
    # random walk, keeping entries bounded; FORKLESS mode: only non-fork moves, biased upward in W
    q = seed; walk = []; last = None
    for _ in range(L):
        if FORKLESS:
            cand = [(k, mutate(q, k, n)) for k in range(n) if k != last]
            cand = [(k, y) for k, y in cand if not is_fork(y, n) and M(y) <= MCAP]
            if not cand:
                break
            if rng.random() < 0.7:
                k, q2 = max(cand, key=lambda z: (W(z[1]), rng.random()))
            else:
                k, q2 = rng.choice(cand)
        else:
            k = rng.randrange(n)
            if k == last:
                continue
            q2 = mutate(q, k, n)
            if M(q2) > MCAP:
                break
        q = q2; walk.append(k); last = k
    t = time.time()
    r = decide_comb(q, n, limit=limit, timeout=300)
    dt = time.time() - t
    uf = unfork(q, n)
    return dict(n=n, R=R, L=L, s=s, seed=seed, walk=walk, q=q, answer=r['answer'], reason=r['reason'], visited=r.get('visited'),
                depth=r.get('depth'), pathlen=len(r['path']) if r['answer'] == 'YES' else None, Mq=M(q), Mroot=M(uf['root']),
                sec=round(dt, 3))


def main():
    ns = [int(x) for x in sys.argv[1].split(',')]
    Rs = [int(x) for x in sys.argv[2].split(',')]
    Ls = [int(x) for x in sys.argv[3].split(',')]
    per, s0, nproc, limit, out = int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7]), sys.argv[8]
    jobs = []
    s = s0 * 10 ** 7
    for n in ns:
        for R in Rs:
            for L in Ls:
                for _ in range(per):
                    s += 1
                    jobs.append((n, R, L, s, limit))
    cnt = {}
    with Pool(nproc) as P, open(out, 'w') as f:
        for r in P.imap_unordered(job, jobs, chunksize=1):
            f.write(json.dumps(r) + '\n'); f.flush()
            cnt[r['answer']] = cnt.get(r['answer'], 0) + 1
            if r['answer'] in ('NO', 'NO*'):
                print('COUNTEREXAMPLE?' if r['answer'] == 'NO*' else 'BUG (NO on YES input)', r, flush=True)
    print(cnt)


if __name__ == '__main__':
    main()
