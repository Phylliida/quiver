"""x2 (exact): validate exact ACCEL-R with SLP top reductions (xaccelr.py) at the selected class O+.
For each instance (rank n fixed by the generator) and each grid value s:
  - fast ACCEL-R (closed-form A~1 runs, A~2 jump): statistics T_l, E_l, D_l, macro-steps, per-episode macro counts;
  - the same with single SLP firings only ('naive', firing cap): the final basis must be IDENTICAL (same play);
  - reference end: plain exact Descent (M.descent) if log2 beta <= PLAIN_BITS, else exact ACCEL (xalgn.accel);
    the ends must agree as sets of rows (both are Pi_phi);
  - exact Lemma D' check on every directly-followed episode; X = log2(H0/h_min), Psi0 = sum log2(h_i^0/h_min)
    (h_min = least final height = least simple-root height).
usage: x2_validate.py OUT GEN N SEED0 NTASKS   (GEN in e1, e2, deep)"""
import sys, json, random, time, signal
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/thmg/code')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/accel/code')
from multiprocessing import Pool
import xaccelr as XA, xalgn, alib, e2_deep
import mutation_acyclic as M

PLAIN_BITS = 24
GEN = None; N = None


class TO(Exception):
    pass


def _alarm(sig, frm): raise TO()


def make(rng, gen, n):
    if gen == 'e1':
        kind = rng.choice(['random', 'nkron', 'naff', 'naff_mix'])
        W = rng.choice([1, 1, 2, 2, 3])
        B0 = alib.rand_acyclic(n, W, rng, p=rng.choice([0.4, 0.6, 0.8]))
        if kind == 'random': path = alib.random_path(n, rng.choice([5, 10, 15, 20, 30, 40]), rng)
        elif kind == 'nkron': path = alib.nested_kronecker(B0, rng.choice([2, 4, 8, 12]), rng.choice([5, 20, 60]), rng, mix=0.2)
        elif kind == 'naff': path = alib.nested_affine(B0, rng.choice([2, 4, 8, 12]), rng.choice([5, 20, 60]), rng, mix=0.2)
        else: path = alib.nested_affine(B0, rng.choice([4, 8, 16]), rng.choice([3, 10, 30]), rng, mix=0.5)
        return kind, B0, path
    if gen == 'rand':                                   # long random mutation paths
        W = rng.choice([1, 2, 3]); B0 = alib.rand_acyclic(n, W, rng, p=rng.choice([0.5, 0.8, 1.0]))
        path = []; B = [r[:] for r in B0]; Lmax = rng.choice([50, 100, 200, 400]); cap = rng.choice([200, 800, 2000])
        while len(path) < Lmax:
            v = rng.choice([u for u in range(n) if not path or u != path[-1]]); B = M.mutate(B, v); path.append(v)
            if alib.beta(B).bit_length() > cap: break
        return gen, B0, path
    if gen == 'hyp':                                    # nested alternations at pairs with |b_ij| >= 3
        B0 = alib.rand_acyclic(n, rng.choice([1, 2, 3]), rng, p=rng.choice([0.6, 0.8, 1.0]))
        i, j = sorted(rng.sample(range(n), 2)); B0[i][j] = rng.choice([3, 3, 4, 5]); B0[j][i] = -B0[i][j]
        B = [r[:] for r in B0]; path = []
        for lev in range(rng.choice([1, 2, 3, 4])):
            big = [(a, b) for a in range(n) for b in range(a + 1, n) if abs(B[a][b]) >= 3]
            if not big: break
            a, b = rng.choice(big)
            if rng.random() < 0.5: a, b = b, a
            k = rng.randint(*((50, 600) if lev == 0 else (5, 100)))
            seq = [a, b] * (k // 2) + ([a] if k % 2 else [])
            if path and seq[0] == path[-1]: seq = seq[1:]
            done = 0
            for v in seq:
                B = M.mutate(B, v); done += 1
                if alib.beta(B).bit_length() > 2500: break
            path += seq[:done]
            suf = alib.random_path(n, rng.choice([0, 1, 3, 6]), rng, prev=path[-1] if path else None)
            for v in suf: B = M.mutate(B, v)
            path += suf
            if alib.beta(B).bit_length() > 2500: break
        return gen, B0, path
    while True:
        W = rng.choice([1, 2, 2, 3])
        B0 = alib.rand_acyclic(n, W, rng, p=rng.choice([0.4, 0.6, 0.8]))
        if alib.kron_pairs(B0) or alib.affine_cycles(B0): break
    B = [r[:] for r in B0]; path = []
    pre = alib.random_path(n, rng.choice([0, 0, 2, 4]), rng)
    for v in pre: B = M.mutate(B, v)
    path += pre
    if gen == 'e2':
        levels = rng.choice([1, 1, 2, 3]); first = rng.choice([(100, 400), (400, 2000), (2000, 6000)]); later = (5, 300)
    else:
        levels = rng.choice([2, 3, 4]); first = rng.choice([(2000, 20000), (20000, 100000)]); later = (10, 5000)
    for lev in range(levels):
        B, seq = e2_deep.translate(B, rng, *(first if lev == 0 else later))
        path += seq
        suf = alib.random_path(n, rng.choice([0, 1, 3, 6]), rng, prev=path[-1] if path else None)
        for v in suf: B = M.mutate(B, v)
        path += suf
    return gen, B0, path


def compact(ep):
    return [ep['level'], ep['r'], ep['typ'], ep['M1'], ep['M2'], ep['M3'] + ep.get('M4', 0), ep['fir'] if ep['fir'] < 10 ** 15 else -1,
            ep['kind'], ep['next'], ep['X'], ep['ratio'], ep['tl'], ep['ties'], ep['a2walls'], ep.get('M4', 0)]


def one(od, s, plain):
    t0 = time.time(); rec = dict(s=str(s))
    try:
        ar = XA.XAccelR(od, s).run()
    except XA.Zero:
        rec['zero'] = 1; return rec
    rec['sec'] = round(time.time() - t0, 2)
    st = ar.st; n = st.n
    hmin = st.H[0]
    for p in st.H:
        if st.lt(p, hmin): hmin = p
    lh = st.log2(hmin)
    l0 = [st.log2(p) - lh for p in ar.H0]
    rec.update(T=ar.T, E=ar.E, D=ar.D, mac=ar.macros, eq=ar.equiv if ar.equiv < 10 ** 15 else -1,
               X=round(max(l0), 3), Psi0=round(sum(l0), 3), maxrun=ar.maxrun,
               dp_n=len(ar.dprime), dp_ok=all(d[1] and d[3] for d in ar.dprime),
               dp_max=max([d[2] for d in ar.dprime], default=None),
               eps=[compact(e) for e in ar.episodes])
    try:
        nv = XA.XAccelR(od, s, runs=False, a2jump=False, jstretch=False, fire_cap=20000, macro_cap=10 ** 5).run()
        rec['naive'] = (nv.st.G == st.G)
        rec['naive_mac'] = nv.macros
    except XA.Cap:
        rec['naive'] = 'cap'
    if plain:
        kind, G = XA.run_plain(od, s); rec['ref'] = 'plain'
    else:
        r = xalgn.accel(od, s); kind, G = r['kind'], r['G']; rec['ref'] = 'accel'
    rec['ref_ok'] = (kind == 'obtuse' and XA.same_end(st.G, G))
    return rec


def task(seed):
    rng = random.Random(seed)
    kind, B0, path = make(rng, GEN, N)
    B = [r[:] for r in B0]
    for v in path:
        B = M.mutate(B, v)
        if alib.beta(B).bit_length() > 3000: return dict(seed=seed, skip='big')
    if M.is_acyclic(B) or not M.is_connected(B): return dict(seed=seed, skip=1)
    bits = alib.beta(B).bit_length()
    rec = dict(seed=seed, gen=GEN, kind=kind, n=N, L=len(path), log2beta=bits)
    signal.signal(signal.SIGALRM, _alarm); signal.alarm(900)
    try:
        od, why = alib.select_od(B)
        if od is None: rec['skip'] = 'select:' + why; return rec
        rec['runs'] = []
        for s in od.grid()[1:]:
            try: rec['runs'].append(one(od, s, bits <= PLAIN_BITS))
            except AssertionError as ex: rec['runs'].append(dict(s=str(s), err='assert ' + str(ex)[:80]))
            except TO: raise
            except Exception as ex: rec['runs'].append(dict(s=str(s), err=type(ex).__name__ + ' ' + str(ex)[:80]))
        ce = None
        for rr in rec['runs']:
            pass
    except TO:
        rec['timeout'] = 1
    finally:
        signal.alarm(0)
    return rec


def init(g, n):
    global GEN, N; GEN = g; N = n


if __name__ == '__main__':
    out, gen, n, s0, nt = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    with Pool(int(sys.argv[6]) if len(sys.argv) > 6 else 36, initializer=init, initargs=(gen, n)) as pool, open(out, 'w') as f:
        for r in pool.imap_unordered(task, range(s0, s0 + nt), chunksize=1):
            f.write(json.dumps(r) + '\n'); f.flush()
