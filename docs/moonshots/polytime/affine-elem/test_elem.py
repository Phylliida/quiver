"""Correctness tests for the elementary affine macro (affine_elem.py).

Per instance (A, C affine, outside nodes, p, h, H):
  (inv)  invariants of the returned state: positions = p0 - A F, H = H0 - sum F h > 0, F >= 0, end is a T-position or
         exhausts C (or the initial state already stops);
  (a)    if the naive macro (fire the least positive C-node, T-test before each firing) ends by exhausting C or at an
         all-nonpositive state, the elementary macro must return the identical state (unique sorting action);
         the category exhaust-vs-T must agree in every case (it is order independent, see NOTES);
  (b)    replay letter by letter of the macro's own play: positive sort of q(tL) - eps b from the identity (each move
         applied to the actual state, checked allowed, state checked unflagged before it), then the recorded final block;
         the replay must end exactly at the returned state, which must be flagged, with no earlier flag; the prefix
         state must equal the random-access state at tL and the prefix length must equal the root count;
  (ra)   random access vs direct positive sort from the identity (elements (S,R) equal) at random parameters, at event
         times and at the queried bisection points;
  (cl)   optional: the round-9 'closed' macro (affine Weyl theory, ugr) with base point g = b/b(delta), when it raises
         no Packet, must return the same state.
usage: test_elem.py OUT SEED0 N [NPROC] [mode]"""
import sys, json, random, time, signal
from fractions import Fraction as Fr
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/polytime/affine-elem')
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/polytime/code')
from affine_elem import AffineComponent
import gen

KINDS = [('A1t', 1)] + [('At', k) for k in range(2, 9)] + [('Dt', k) for k in range(4, 9)] + \
        [('E6t', 6), ('E7t', 7), ('E8t', 8)]


class TO(Exception):
    pass


def _alarm(s, f):
    raise TO()


def make_instance(rng, kind=None, nout=None, level=None, X=None, pmax=None, hmode=None, hmode_H=None):
    kind = kind or rng.choice(KINDS)
    size, edges = gen.affine_edges(*kind)
    nout = rng.choice([0, 0, 1, 1, 2, 3]) if nout is None else nout
    r = size + nout
    nodes = list(range(r))
    rng.shuffle(nodes)
    Cn = nodes[:size]
    A = [[2 if i == j else 0 for j in range(r)] for i in range(r)]
    for (a, b, w) in edges:
        A[Cn[a]][Cn[b]] = A[Cn[b]][Cn[a]] = -w
    inside = set(Cn)
    ent = rng.choice([[0, 0, 1], [0, 1, 2], [0, 0, 1, 3]])
    for i in range(r):
        for j in range(i + 1, r):
            if i in inside and j in inside:
                continue
            A[i][j] = A[j][i] = -rng.choice(ent)
    C = sorted(Cn)
    return A, C, '%s%d' % kind


def make_start(rng, A, C, delta, level=None, pmax=None, hmode=None, X=None, Hmode=None, zp=None):
    r = len(A)
    n = len(C)
    pmax = pmax or rng.choice([1, 2, 3, 5, 10, 30])
    zp = rng.choice([0.0, 0.3, 0.6]) if zp is None else zp
    while True:
        p = [0 if rng.random() < zp else rng.randint(-pmax, pmax) for _ in range(r)]
        level = level or rng.choice(['neg', 'zero', 'pos'])
        tgt = {'neg': -rng.choice([1, 1, 1, 2, 3, 5]), 'zero': 0, 'pos': rng.choice([1, 1, 2, 3, 7])}[level]
        i0 = next(i for i in range(n) if delta[i] == 1)
        rest = sum(delta[i] * p[C[i]] for i in range(n) if i != i0)
        p[C[i0]] = tgt - rest
        if any(p[j] > 0 for j in C):
            break
    hmode = hmode or rng.choice(['equal', 'small', 'rand', 'frac'])
    if hmode == 'equal':
        h = [1] * r
    elif hmode == 'small':
        h = [rng.randint(1, 3) for _ in range(r)]
    elif hmode == 'rand':
        h = [rng.randint(1, 20) for _ in range(r)]
    else:
        h = [Fr(rng.randint(1, 30), rng.randint(1, 7)) for _ in range(r)]
    X = X if X is not None else rng.choice([2, 4, 6, 8, 10, 12, 14, 16])
    H = min(h) * 2 ** X + rng.choice([0, 0, 1, Fr(1, 3)])
    return p, h, H, level, hmode, X


# --------------------------------------------------------------------------------------------- reference plays
def tpos(p, h, H):
    if all(x <= 0 for x in p):
        return 'dom'
    for s in range(len(p)):
        if p[s] > 0 and p[s] * h[s] >= H:
            return 'T'
    return None


def fire(A, p, h, H, F, Cidx, j):
    val = p[j]
    assert val > 0, 'illegal: nonpositive'
    nH = H - val * h[j]
    assert nH > 0, 'illegal: height'
    for k in range(len(p)):
        if A[j][k]:
            p[k] -= val * A[j][k]
    F[Cidx[j]] += val
    return nH


def naive(A, C, p, h, H, cap=2 * 10 ** 6, order='least', rng=None):
    p = list(p)
    F = [0] * len(C)
    Cidx = {j: a for a, j in enumerate(C)}
    nf = 0
    while True:
        t = tpos(p, h, H)
        if t:
            return p, H, F, t, nf
        pos = [j for j in C if p[j] > 0]
        if not pos:
            return p, H, F, 'exhaust', nf
        j = pos[0] if order == 'least' else rng.choice(pos)
        H = fire(A, p, h, H, F, Cidx, j)
        nf += 1
        if nf > cap:
            raise OverflowError('naive cap')


def check_invariants(A, C, p0, h, H0, res):
    r = len(A)
    Fl = [0] * r
    for a, j in enumerate(C):
        Fl[j] = res['F'][a]
    for k in range(r):
        if res['p'][k] != p0[k] - sum(Fl[s] * A[s][k] for s in range(r)):
            return 'positions != p0 - A F'
    if res['H'] != H0 - sum(Fl[s] * h[s] for s in range(r)):
        return 'height inconsistent'
    if not res['H'] > 0:
        return 'nonpositive height'
    if any(x < 0 for x in res['F']):
        return 'negative total'
    e = res['end']
    t = tpos(res['p'], h, res['H'])
    if e in ('T', 'dom', 'init-T', 'init-dom'):
        if t is None:
            return 'end claimed T but is not'
    elif e in ('exhaust', 'init-noCpos'):
        if any(res['p'][j] > 0 for j in C):
            return 'end claimed exhaust but a C node is positive'
        if t is not None:
            return 'exhaust end is a T-position but reported exhaust'
    else:
        return 'unknown end'
    return None


def replay(ac, p0, h, H0, res, cap=10 ** 6):
    """letter-by-letter replay of the macro's play.  Returns (status, info)."""
    A = ac.A
    C = ac.C
    n = ac.n
    b, bd, v = res['b'], res['bd'], res['v']
    tL = res['tL']
    q = [Fr(-b[i], bd) + tL * v[i] for i in range(n)]
    try:
        E, word = ac.sort_direct(q, b, cap=cap)
    except OverflowError:
        return 'skip', None
    if res['end'] == 'exhaust':
        full = word
    else:
        full = word + res['block']
    p = list(p0)
    H = H0
    F = [0] * n
    Cidx = {j: a for a, j in enumerate(C)}
    for k, i in enumerate(full):
        if tpos(p, h, H):
            return 'fail', 'flag before move %d of %d' % (k, len(full))
        try:
            H = fire(A, p, h, H, F, Cidx, C[i])
        except AssertionError as ex:
            return 'fail', 'move %d: %s' % (k, ex)
        if k == len(word) - 1:
            # prefix end: compare with random access state at tL
            stp, stH, stF = ac.actual(ac.ra(q, b)[0], p0, h, H0)
            if stp != p or stH != H or stF != F:
                return 'fail', 'prefix state != random access state'
    if len(word) != res.get('prefix_len', len(word)) and res['end'] != 'exhaust':
        return 'fail', 'prefix length %d != count %d' % (len(word), res['prefix_len'])
    if res['end'] == 'exhaust' and len(word) != res['letters']:
        return 'fail', 'exhaust length %d != count %d' % (len(word), res['letters'])
    if p != res['p'] or H != res['H'] or F != res['F']:
        return 'fail', 'replay end != macro end'
    t = tpos(p, h, H)
    if res['end'] == 'exhaust':
        if t or any(p[j] > 0 for j in C):
            return 'fail', 'replay end not exhaust'
    elif not t:
        return 'fail', 'replay end not T'
    return 'ok', len(full)


def replay_ev(ac, p0, h, H0, res, cap=2 * 10 ** 5):
    """replay in the order the prefix family implies: events of q(t) in increasing t; at each distinct event time tau
    append the positive sort of q(s) (s a sample just right of tau) to the current word.  Checks the prover's claims:
    before each block q(tau) o w <= 0 on simple roots; each appended letter is a zero coordinate of q(tau) o w; block
    size = number of roots with event time tau <= C(n+3,3); every move allowed for the actual state, no earlier flag;
    the state reached at tL equals the macro's prefix state; then the recorded final block ends at the macro's end."""
    from math import comb
    A = ac.A
    C = ac.C
    n = ac.n
    b, bd, v = res['b'], res['bd'], res['v']
    tL = res['tL']
    if res['end'] == 'exhaust':
        tend = tL
    else:
        tend = tL
    if res['letters'] > cap:
        return 'skip', None
    ev = {}
    for (z0, vz, bz, lm) in res['lmin']:
        l = lm
        while True:
            t = (bz + l * bd) / (bd * vz)
            if t >= tend:
                break
            ev[t] = ev.get(t, 0) + 1
            l += 1
    times = sorted(ev)
    Bw = list(b)
    Vw = list(v)
    p = list(p0)
    H = H0
    F = [0] * n
    Cidx = {j: a for a, j in enumerate(C)}
    maxblk = 0
    bound = comb(n + 3, 3)
    for k, tau in enumerate(times):
        s = (tau + (times[k + 1] if k + 1 < len(times) else tend)) / 2
        qt = [Fr(-Bw[i], bd) + tau * Vw[i] for i in range(n)]
        if any(x > 0 for x in qt):
            return 'fail', 'q(tau) o w has a positive coordinate before the block'
        blk = 0
        while True:
            qs = [Fr(-Bw[i], bd) + s * Vw[i] for i in range(n)]
            if any(x == 0 for x in qs):
                return 'fail', 'zero coordinate at a non-event sample'
            i = next((i for i in range(n) if qs[i] > 0), None)
            if i is None:
                break
            if Fr(-Bw[i], bd) + tau * Vw[i] != 0:
                return 'fail', 'appended letter not a zero coordinate at the event'
            if tpos(p, h, H):
                return 'fail', 'flag before an event-order move'
            try:
                H = fire(A, p, h, H, F, Cidx, C[i])
            except AssertionError as ex:
                return 'fail', 'event-order move: %s' % ex
            Bw = ac.fire_row(Bw, i)
            Vw = ac.fire_row(Vw, i)
            blk += 1
        if blk != ev[tau]:
            return 'fail', 'block size %d != roots at event %d' % (blk, ev[tau])
        if blk > bound:
            return 'fail', 'block size %d > C(n+3,3)' % blk
        maxblk = max(maxblk, blk)
    # state at tL must equal the random-access state
    q = [Fr(-b[i], bd) + tL * v[i] for i in range(n)]
    stp, stH, stF = ac.actual(ac.ra(q, b)[0], p0, h, H0)
    if stp != p or stH != H or stF != F:
        return 'fail', 'event-order prefix state != random access state'
    if res['end'] != 'exhaust':
        for i in res['block']:
            if tpos(p, h, H):
                return 'fail', 'flag inside final block (event order)'
            try:
                H = fire(A, p, h, H, F, Cidx, C[i])
            except AssertionError as ex:
                return 'fail', 'final block move: %s' % ex
    if p != res['p'] or H != res['H'] or F != res['F']:
        return 'fail', 'event-order replay end != macro end'
    return 'ok', maxblk


def is_event(res, t):
    bd = res['bd']
    for (z0, vz, bz, lm) in res['lmin']:
        y = (t * bd * vz - bz) / bd
        if y.denominator == 1 and y >= lm:
            return True
    return False


def event_times(res, tmax, limit=50):
    out = set()
    bd = res['bd']
    for (z0, vz, bz, lm) in res['lmin']:
        l = lm
        while True:
            t = (bz + l * bd) / (bd * vz)
            if t > tmax or len(out) > limit:
                break
            if t > 0:
                out.add(t)
            l += 1
    return sorted(out)


def ra_check(ac, res, rng, ts, cap=2 * 10 ** 5):
    """compare random access with the direct positive sort from the identity."""
    n = ac.n
    b, bd, v = res['b'], res['bd'], res['v']
    bad = 0
    done = 0
    for t in ts:
        q = [Fr(-b[i], bd) + t * v[i] for i in range(n)]
        try:
            Ed, word = ac.sort_direct(q, b, cap=cap)
        except OverflowError:
            continue
        Er, tail = ac.ra(q, b)
        done += 1
        if Ed != Er:
            bad += 1
        if len(word) != ac.count_letters(t, b, bd, v, res['lmin']):
            bad += 1
    return done, bad


def closed_check(A, C, p0, h, H0, res):
    """round-9 closed macro (affine Weyl group theory) with g = b/b(delta)."""
    from reduce import AffMacro, Game, Packet
    am = AffMacro(A, C)
    b, bd = res['b'], res['bd']
    g = {j: Fr(b[a], bd) for a, j in enumerate(C)}
    # marks must equal delta
    for a, j in enumerate(C):
        if am.marks[j] != res_delta(A, C)[a]:
            return 'marks != delta'
    G = Game(A, p0, h, H0)
    try:
        nf = am.closed(G, g)
    except Packet:
        return 'packet'
    Fc = [-0] * len(C)
    for a, j in enumerate(C):
        Fc[a] = G.c[j]
    if G.p != res['p'] or G.H != res['H'] or Fc != res['F']:
        return 'MISMATCH'
    if nf != res['letters']:
        return 'MISMATCH-count'
    return 'same'


_DCACHE = {}


def res_delta(A, C):
    key = (tuple(map(tuple, A)), tuple(C))
    if key not in _DCACHE:
        from affine_elem import kernel_vector
        _DCACHE[key] = kernel_vector([[A[i][j] for j in C] for i in C])
    return _DCACHE[key]


def check_instance(ac, A, C, p, h, H, rng, mode, rec):
    t0 = time.time()
    res = ac.macro(p, h, H)
    rec['sec'] = round(time.time() - t0, 3)
    rec['end'] = res['end']
    if res['end'] == 'T':
        tn = [s_ for s_ in range(len(A)) if res['p'][s_] > 0 and res['p'][s_] * h[s_] >= res['H']]
        rec['T_where'] = 'in' if all(s_ in C for s_ in tn) else ('out' if not any(s_ in C for s_ in tn) else 'both')
        rec['T_eq'] = int(any(res['p'][s_] * h[s_] == res['H'] for s_ in tn))
    rec['letters'] = res['letters']
    rec['bisect'] = res.get('bisect', 0)
    rec['block'] = len(res.get('block', []))
    rec['block_full'] = res.get('block_full', 0)
    rec['ops'] = ac.ops.c
    rec['bits'] = ac.ops.maxbits
    fails = []
    inv = check_invariants(A, C, p, h, H, res)
    if inv:
        fails.append('inv:' + inv)
    # (a) naive
    try:
        np_, nH, nF, nend, nnf = naive(A, C, p, h, H)
        rec['naive_end'] = nend
        rec['naive_len'] = nnf
        ex_m = res['end'] in ('exhaust', 'init-noCpos')
        ex_n = nend == 'exhaust'
        if ex_m != ex_n:
            fails.append('a:category %s vs naive %s' % (res['end'], nend))
        if nend in ('exhaust', 'dom') or res['end'] in ('exhaust', 'dom', 'init-noCpos'):
            if np_ != res['p'] or nH != res['H'] or nF != res['F']:
                fails.append('a:exhaust/dom state != naive')
            else:
                rec['a_same'] = 1
            if nnf != res['letters']:
                fails.append('a:length %d != naive %d' % (res['letters'], nnf))
    except OverflowError:
        rec['naive_end'] = 'cap'
    # (b) replay
    if not res['end'].startswith('init'):
        st, info = replay(ac, p, h, H, res)
        rec['replay'] = st
        if st == 'fail':
            fails.append('b:' + info)
        st2, info2 = replay_ev(ac, p, h, H, res)
        rec['replay_ev'] = st2
        if st2 == 'fail':
            fails.append('bev:' + info2)
        elif st2 == 'ok':
            rec['ev_maxblk'] = info2
        if res['end'] in ('exhaust', 'dom'):
            try:
                rp, rH, rF, rend, rnf = naive(A, C, p, h, H, order='rand', rng=rng)
                rec['a_rand_same'] = int(rp == res['p'] and rH == res['H'] and rF == res['F'])
                if not rec['a_rand_same']:
                    fails.append('a:random-order naive differs at exhaustion')
            except OverflowError:
                pass
        # ties diagnostics
        rec['tL_event'] = int(is_event(res, res['tL'])) if res.get('tL') is not None else 0
        rec['mid_event'] = sum(is_event(res, t) for t in res.get('queried', []))
        # (ra) random access vs direct sort
        tmax = res['tR'] if res.get('tR') is not None else res['U']
        ts = [res['tL']] + ([res['tR']] if res.get('tR') is not None else [])
        ts += [tmax * Fr(rng.randint(1, 1000), 1000) for _ in range(3)]
        evs = event_times(res, tmax)
        ts += rng.sample(evs, min(4, len(evs)))
        ts += rng.sample(res.get('queried', []), min(3, len(res.get('queried', []))))
        dn, bad = ra_check(ac, res, rng, ts)
        rec['ra_done'] = dn
        if bad:
            fails.append('ra:%d mismatches' % bad)
        if mode == 'closed' or (mode == 'std' and rng.random() < 0.2):
            rec['closed'] = closed_check(A, C, p, h, H, res)
            if rec['closed'].startswith('MISMATCH') or rec['closed'].startswith('marks'):
                fails.append('cl:' + rec['closed'])
    rec['fails'] = fails
    return rec


def task(seed, mode='std'):
    rng = random.Random(seed)
    rec = dict(seed=seed, mode=mode)
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(900)
    try:
        A, C, typ = make_instance(rng)
        ac = AffineComponent(A, C, power=rng.choice(['matrix', 'closed']) if mode != 'std' else 'matrix')
        Hmode = 'pow2'
        for _try in range(20):
            kw = {}
            if mode == 'ties':
                kw = dict(pmax=rng.choice([1, 1, 2]), zp=rng.choice([0.5, 0.7]), hmode=rng.choice(['equal', 'equal', 'small']))
            elif mode == 'bigX':
                kw = dict(X=rng.choice([16, 18, 20, 22]), pmax=rng.choice([3, 10, 100, 1000]))
            p, h, H, level, hmode, X = make_start(rng, A, C, ac.delta, **kw)
            if tpos(p, h, H) is None or rng.random() < 0.05:
                break
        if mode == 'eqT' or (mode in ('std', 'ties') and rng.random() < 0.25):
            # targeted equality T: run a naive play with a huge height, stop at a random step, make that state a
            # T-position with equality p_s h_s == H_current
            Hbig = min(h) * 2 ** 40
            pp = list(p)
            HH = Hbig
            Cidx = {j: a for a, j in enumerate(C)}
            F = [0] * len(C)
            ksteps = rng.randint(1, 60)
            for _ in range(ksteps):
                pos = [j for j in C if pp[j] > 0]
                if not pos:
                    break
                HH = fire(A, pp, h, HH, F, Cidx, rng.choice(pos))
            cands = [s for s in range(len(A)) if pp[s] > 0]
            if cands:
                s = rng.choice(cands)
                H = (Hbig - HH) + pp[s] * h[s]
                Hmode = 'eqT'
        rec.update(typ=typ, r=len(A), n=len(C), nout=len(A) - len(C), level=level, hmode=hmode, X=X, Hmode=Hmode,
                   M=ac.M, k=ac.k)
        check_instance(ac, A, C, p, h, H, rng, mode, rec)
    except TO:
        rec['timeout'] = 1
    except AssertionError as ex:
        import traceback
        rec['err'] = 'assert ' + str(ex)[:300] + ' ' + traceback.format_exc()[-600:]
    except Exception as ex:
        import traceback
        rec['err'] = type(ex).__name__ + ' ' + str(ex)[:300] + ' ' + traceback.format_exc()[-600:]
    finally:
        signal.alarm(0)
    return rec


def _t(args):
    return task(*args)


if __name__ == '__main__':
    out, s0, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    npr = int(sys.argv[4]) if len(sys.argv) > 4 else 32
    mode = sys.argv[5] if len(sys.argv) > 5 else 'std'
    from multiprocessing import Pool
    t0 = time.time()
    cnt = dict(n=0, err=0, to=0, fail=0)
    with Pool(npr) as pool, open(out, 'w') as fo:
        for rec in pool.imap_unordered(_t, [(s, mode) for s in range(s0, s0 + n)], chunksize=2):
            fo.write(json.dumps(rec, default=str) + '\n')
            fo.flush()
            cnt['n'] += 1
            cnt['err'] += 'err' in rec
            cnt['to'] += 'timeout' in rec
            cnt['fail'] += bool(rec.get('fails'))
            if 'err' in rec or rec.get('fails'):
                print('BAD', rec['seed'], rec.get('err', '')[:300], rec.get('fails'), flush=True)
            if cnt['n'] % 500 == 0:
                print(cnt, round(time.time() - t0), flush=True)
    print('final', cnt, round(time.time() - t0), flush=True)
