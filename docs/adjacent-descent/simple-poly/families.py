"""Instance generators for the accelerated-descent experiments. Writes JSONL lines
{id, family, B, truth, meta}; truth is 'YES'/'NO' when known by construction (mutations preserve the answer)."""
import sys, json, random, ast, itertools
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M


def maxbits(B): return max(abs(x).bit_length() for r in B for x in r)


def is_wild_acyclic(B):
    n = len(B)
    O = frozenset((x, y) for x in range(n) for y in range(n) if B[x][y] > 0)
    import select_lib as SL
    order = SL.lin_ext(n, O)
    if order is None: return False
    return M.ExactOrder(B, order).type == 'wild'


sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/select/code')


def random_wild_acyclic(rng, n, mult=(1, 3), p=0.6):
    while True:
        perm = list(range(n)); rng.shuffle(perm)
        B = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < p:
                    m = rng.randint(*mult); B[perm[i]][perm[j]] = m; B[perm[j]][perm[i]] = -m
        if M.is_connected(B) and is_wild_acyclic(B): return B


def deep_mutate(rng, B, length, greedy=0.8, Xcap=None):
    seq = []; last = None; n = len(B)
    for _ in range(length):
        if Xcap is not None and maxbits(B) >= Xcap: break
        ks = [k for k in range(n) if k != last]
        if rng.random() < greedy:
            best = max(ks, key=lambda k: (maxbits(M.mutate(B, k)), rng.random()))
        else: best = rng.choice(ks)
        B = M.mutate(B, best); seq.append(best); last = best
    return B, seq


# ---------------------------------------------------------------------------------------------------------------------
# affine stretch: repeat a mutation word K times in closed form, valid when every intermediate entry is an affine
# function of the repetition index j with constant sign on [0, K] (then the mutation rule is the same linear map
# at every repetition, so by induction the extrapolation is exact).
# ---------------------------------------------------------------------------------------------------------------------

def stages(B, word):
    out = [B]
    for k in word: B = M.mutate(B, k); out.append(B)
    return out


def affine_repeat(B, word, K, pre=3, probe=7):
    """B after (pre + K) repetitions of word, or None if the linear sign-stable extrapolation is not certified."""
    for _ in range(pre):
        for k in word: B = M.mutate(B, k)
    n = len(B); samples = []; C = B
    for j in range(probe):
        samples.append(stages(C, word)); C = samples[-1][-1]
    for i in range(len(word) + 1):
        for x in range(n):
            for y in range(n):
                v = [samples[j][i][x][y] for j in range(probe)]
                d1 = v[1] - v[0]
                if any(v[j] != v[0] + j * d1 for j in range(probe)): return None    # not affine in j
                f0, fK = v[0], v[0] + K * d1
                if d1 != 0 and (f0 == 0 or fK == 0 or (f0 > 0) != (fK > 0)): return None   # sign change
    return [[samples[0][0][x][y] + K * (samples[1][0][x][y] - samples[0][0][x][y]) for y in range(n)] for x in range(n)]


def fam1():
    for j in range(1, 61):
        k = 2 ** j
        yield dict(id='U_k j=%d' % j, family='Uk', B=M.from_upper((k + 2, -k, 2)), truth='YES', meta=dict(j=j, k=k))


def fam2(seed=1, per=3, targets=(8, 16, 32, 64, 128, 256, 512, 1024, 2048)):
    rng = random.Random(seed)
    for n in range(3, 8):
        for Xt in targets:
            for t in range(per):
                B0 = random_wild_acyclic(rng, n)
                g = (0.0, 0.3, 0.7)[t % 3]
                B, seq = deep_mutate(rng, B0, 300, greedy=g, Xcap=Xt)
                if M.is_acyclic(B): continue
                yield dict(id='deep n=%d X>=%d t=%d' % (n, Xt, t), family='deep', B=B, truth='YES',
                           meta=dict(n=n, Xt=Xt, L=len(seq), greedy=g, B0=B0, seq=seq))


def affine_seeds():
    # (name, B0, word): affine subquiver + wild part, word = source sequence of the affine part
    out = []
    # A2~ on {0,1,2}: 0->1->2, 0->2 ; wild Kronecker-3 on {3,4}; attachment variants
    for att in [((2, 3), 1), ((3, 0), 1), ((3, 1), 1), ((2, 3), 2), ((3, 2), 1)]:
        B = [[0] * 5 for _ in range(5)]
        for (x, y, m) in [(0, 1, 1), (1, 2, 1), (0, 2, 1), (3, 4, 3), (att[0][0], att[0][1], att[1])]:
            B[x][y] = m; B[y][x] = -m
        for word in ([0, 1, 2], [2, 1, 0]):
            out.append(('A2~+K3 att%s%s' % (att, word), B, word))
    # A2~ + single vertex with a double arrow
    for att in [((2, 3), 2), ((3, 0), 2), ((3, 1), 3)]:
        B = [[0] * 4 for _ in range(4)]
        for (x, y, m) in [(0, 1, 1), (1, 2, 1), (0, 2, 1), (att[0][0], att[0][1], att[1])]:
            B[x][y] = m; B[y][x] = -m
        for word in ([0, 1, 2], [2, 1, 0]):
            out.append(('A2~+v att%s%s' % (att, word), B, word))
    # D4~: centre 0, leaves 1..4 -> 0 ; extra vertex 5 attached to a leaf (or 2 vertices with K3)
    for att in [((5, 4), 2), ((4, 5), 2), ((5, 4), 3)]:
        B = [[0] * 6 for _ in range(6)]
        for (x, y, m) in [(1, 0, 1), (2, 0, 1), (3, 0, 1), (4, 0, 1), (att[0][0], att[0][1], att[1])]:
            B[x][y] = m; B[y][x] = -m
        for word in ([1, 2, 3, 4, 0], [0, 4, 3, 2, 1]):
            out.append(('D4~+v att%s%s' % (att, word), B, word))
    B = [[0] * 7 for _ in range(7)]
    for (x, y, m) in [(1, 0, 1), (2, 0, 1), (3, 0, 1), (4, 0, 1), (5, 4, 1), (5, 6, 3)]:
        B[x][y] = m; B[y][x] = -m
    for word in ([1, 2, 3, 4, 0], [0, 4, 3, 2, 1]):
        out.append(('D4~+K3 %s' % word, B, word))
    return out


def fam3(seed=3, js=(2, 4, 6, 8, 12, 16, 20, 24, 32, 40, 50, 60), mixes=(0, 3, 10)):
    rng = random.Random(seed)
    for name, B0, word in affine_seeds():
        if not (M.is_connected(B0) and is_wild_acyclic(B0)): continue
        for j in js:
            K = 2 ** j
            B1 = affine_repeat(B0, word * 2, K)         # doubled word: the Coxeter maps have eigenvalue -1
            if B1 is None: break
            for mix in mixes:
                B, seq = deep_mutate(rng, B1, mix, greedy=0.0, Xcap=maxbits(B1) + 40) if mix else (B1, [])
                if M.is_acyclic(B): continue
                yield dict(id='aff %s j=%d mix=%d' % (name, j, mix), family='affine', B=B, truth='YES',
                           meta=dict(seed=name, j=j, K=K, mix=mix, B0=B0, word=word, seq=seq))
    # deep random mutations of the attached quivers (no closed-form stretch)
    for name, B0, word in affine_seeds()[::2]:
        if not (M.is_connected(B0) and is_wild_acyclic(B0)): continue
        for L in (20, 60, 150):
            B, seq = deep_mutate(rng, B0, L, greedy=0.0, Xcap=(16, 128, 1024)[(20, 60, 150).index(L)])
            yield dict(id='affdeep %s L=%d' % (name, L), family='affine-deep', B=B, truth='YES',
                       meta=dict(seed=name, L=L, B0=B0, seq=seq))


def impostor_rows():
    rows = []
    for f in ['batch1.log', 'batch2.log']:
        for line in open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/impostor/' + f):
            if line.startswith('['):
                v = ast.literal_eval(line[:line.index(']') + 1]); ans = line.split()[6]
                rows.append((v, ans))
    return rows


def fam4(seed=4, nrand=(40, 40), nbig=24):
    rng = random.Random(seed)
    for i, (v, ans) in enumerate(impostor_rows()):
        yield dict(id='batch %s' % (v,), family='batch' + ans, B=M.from_upper(tuple(v)), truth=ans, meta=dict(v=v))
    yield dict(id='FN Q', family='FN', B=M.from_upper((1, 2, -2, 0, -2, 2)), truth='NO', meta={})
    yield dict(id="FN Q'", family='FN', B=M.from_upper((-1, 2, 0, 0, -2, -2)), truth='YES', meta={})
    # random rank-4/5 quivers, truth by decider (filled in by the runner); entries in [-3,3] and [-12,12]
    for n, cnt in zip((4, 5), nrand):
        for t in range(cnt):
            r = 3 if t % 2 == 0 else 12
            while True:
                B = M.from_upper(tuple(rng.randint(-r, r) for _ in range(n * (n - 1) // 2)), n)
                if M.is_connected(B) and not M.is_acyclic(B): break
            yield dict(id='rand n=%d r=%d t=%d' % (n, r, t), family='rand%d' % n, B=B, truth=None, meta=dict(r=r))
    # deep mutations of the NO batch quivers and FN Q (large entries, truth NO by invariance)
    nos = [M.from_upper(tuple(v)) for v, a in impostor_rows() if a == 'NO'] + [M.from_upper((1, 2, -2, 0, -2, 2))]
    for t in range(nbig):
        B0 = nos[t % len(nos)]; L = (10, 30, 80)[t % 3]
        B, seq = deep_mutate(rng, B0, L, greedy=0.3, Xcap=(16, 128, 1024)[t % 3])
        yield dict(id='NOdeep %d L=%d' % (t, L), family='NOdeep', B=B, truth='NO', meta=dict(B0=B0, L=L, seq=seq))


if __name__ == '__main__':
    which = sys.argv[1]; out = sys.argv[2]
    gen = dict(fam1=fam1, fam2=fam2, fam3=fam3, fam4=fam4)[which]
    with open(out, 'w') as f:
        for ins in gen():
            ins['n'] = len(ins['B']); ins['X'] = maxbits(ins['B'])
            f.write(json.dumps(ins) + '\n')
