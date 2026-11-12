"""Validate mutation_acyclic.decide(orders='auto') against stored exact results and the Rust full search."""
import sys, json, time, subprocess, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
from multiprocessing import Pool
RUST = '/home/bepis/math/quiver-mutation/rust/dist/mutation-acyclic'
def rust_answer(u, timeout=600):
    try:
        out = subprocess.run([RUST, '--upper=' + ','.join(map(str, u))], capture_output=True, text=True, timeout=timeout).stdout
        return out.split('\n')[0].split(':')[1].strip()
    except subprocess.TimeoutExpired: return 'TIMEOUT'
def work(args):
    u, ref = args; B = M.from_upper(tuple(u)); t = time.time()
    r = M.decide(B)            # orders='auto', verify=True (YES certificates re-checked)
    dt = time.time() - t
    if ref is None: ref = rust_answer(u)
    return u, ref, r.answer, round(dt, 3), r.reason if not r.components else 'components'
if __name__ == '__main__':
    D = '/home/bepis/math/quiver-mutation/docs/moonshots/tools/data/'
    jobs = []
    for f in ['py_selftest.jsonl', 'py_disc.jsonl', 'py_r4b2.jsonl', 'py_r4b3.jsonl']:
        for l in open(D + f): rec = json.loads(l); jobs.append((rec['u'], rec['answer']))
    for l in open(D + 'cases_r5.jsonl'): jobs.append((json.loads(l), None))
    rnd = random.Random(2026)
    for n, W, cnt in [(5, 2, 40), (6, 1, 25), (6, 2, 15), (7, 1, 10)]:
        for _ in range(cnt):
            while True:
                Q = M.from_upper(tuple(rnd.randint(0, W) for _ in range(n * (n - 1) // 2)), n)
                if M.is_connected(Q): break
            B = Q
            for _ in range(rnd.randint(1, 6)): B = M.mutate(B, rnd.randrange(n))
            jobs.append((list(M.upper(B)), None))
            jobs.append((list(rnd.choice([-1, 1]) * rnd.randint(0, W) for _ in range(n * (n - 1) // 2)), None))
    print('jobs', len(jobs), flush=True)
    bad = 0; tmax = 0; tsum = 0; reasons = {}; outf = open('validate_auto_results.jsonl', 'w')
    with Pool(6) as pool:
        for u, ref, a, dt, why in pool.imap_unordered(work, jobs, chunksize=1):
            outf.write(json.dumps(dict(u=u, ref=ref, auto=a, sec=dt, why=why)) + '\n'); outf.flush()
            tsum += dt; tmax = max(tmax, dt); key = why.split(':')[0][:40]; reasons[key] = reasons.get(key, 0) + 1
            if ref != a and ref != 'TIMEOUT': bad += 1; print('DISAGREE', u, 'ref', ref, 'auto', a, why, flush=True)
            elif dt > 5: print('slow', u, a, dt, why, flush=True)
    print('SUMMARY jobs', len(jobs), 'disagreements', bad, 'auto tsum', round(tsum, 1), 'tmax', tmax, flush=True)
    for k, v in sorted(reasons.items(), key=lambda x: -x[1]): print('  ', v, k)
