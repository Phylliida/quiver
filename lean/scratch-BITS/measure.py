"""Measure the bit sizes of the committed pipeline (python3 -I measure.py TM [--allpairs])."""
import sys, os, math, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pipeline import *


def classify_rel(idx, n):
    # presRels order: xyComm, 3 per quad (T, X, Y), kComm t, kComm r_j
    if idx == 0:
        return 'xy'
    if idx <= 3 * n:
        return ['T', 'X', 'Y'][(idx - 1) % 3]
    return 'kc'


def main():
    tm = sys.argv[1]
    allpairs = '--allpairs' in sys.argv
    Q, nS, delta = parse_bb(tm)
    d = build(Q, nS, delta)
    rels, u, k, M = d['rels'], d['u'], d['k'], d['M']
    n = len(d['quads'])
    r = len(rels)
    rels2 = [two_gen_word(w) for w in rels]
    u2 = two_gen_word(u)
    mT = 8 * (1 + r)
    print(f'TM {tm}: Q={Q} nS={nS} M={M} quads={n} k={k} r={r} mT={mT} N={50*mT+52}')
    L0 = [len(w) for w in rels]
    L2 = [len(w) for w in rels2]
    L2r = [len(free_reduce(w)) for w in rels2]
    print('relator length (gens): max', max(L0), 'sum', sum(L0))
    print('relator length (a,t):  max', max(L2), 'sum', sum(L2), ' reduced max', max(L2r), 'sum', sum(L2r))
    # by class
    cls = {}
    for i, w in enumerate(rels):
        c = classify_rel(i, n)
        cls.setdefault(c, []).append(i)
    t0 = time.time()
    gl = g_list(2, rels2)
    assert len(gl) == mT
    # normals: relator matrices first, then products with generators
    relm = [wmat(substW(w)) for w in rels2]
    gens = all_gens(2)
    genm = [gmat(gen_idx(q)) for q in gens]
    normals = [(1, 0, 0, 1)] + genm + relm + [mmul(g, rm) for g in genm for rm in relm]
    # spot-check against direct wmat on gList
    for i in [0, 1, 5, 8, 9, mT - 1, mT // 2]:
        assert wmat(gl[i]) == normals[i], i
    nb = [maxbits(v) for v in normals]
    print(f'normals computed in {time.time()-t0:.1f}s; max bits {max(nb)}, mean {sum(nb)/len(nb):.0f}')
    for c, idxs in cls.items():
        b = [maxbits(relm[i]) for i in idxs]
        l = [L2[i] for i in idxs]
        print(f'  class {c}: {len(idxs)} relators, (a,t)-len max {max(l)} mean {sum(l)/len(l):.0f};'
              f' matrix bits max {max(b)} mean {sum(b)/len(b):.0f}; bits/letter(Gen) {max(b)/(2*max(l)):.2f}')
    # input word
    cw = [(('x',), True)] + substW(u2) + [(('x',), False)] + inv_word(substW(u2))
    W = wmat(cw)
    print('input word u: len gens', len(u), '(a,t)', len(u2), ' W bits', maxbits(W))
    # Amat max: biggest normals
    order = sorted(range(mT), key=lambda i: -nb[i])
    top = order[:60]
    Amax = 0
    for i in top:
        for j in top:
            Amax = max(Amax, abs(bil(normals[i], normals[j])))
    if allpairs:
        Asum_bits = 0
        Amax2 = 0
        for i in range(mT):
            vi = normals[i]
            for j in range(i + 1, mT):
                a = bil(vi, normals[j])
                Amax2 = max(Amax2, abs(a))
                Asum_bits += bits(a)
        print('all pairs: max|A| bits', bits(Amax2), ' mean bits(A_ij) over i<j', Asum_bits / (mT * (mT - 1) / 2))
        Amax = max(Amax, Amax2)
    Lodd = 2 * Amax + 3
    Kstar = Lodd + Amax // 2
    pmax = Kstar + 2 * mT + 4 + 1 + 2 * mT + 3
    print(f'max|A| bits {bits(Amax)}; Lodd bits {bits(Lodd)}; Kstar bits {bits(Kstar)}; p_f bits {bits(pmax)}')
    print(f'triangle 4p^2 bits {bits(4*pmax*pmax)}; marker 8p bits {bits(8*pmax)}')
    Xmax = max(max(abs(z) for z in v) for v in normals)
    print(f'data X max 8 p |v| bits {bits(8*pmax*Xmax)}')
    # Y rows: bil(W E_a, v_t)
    Ymax = 0
    for v in [normals[i] for i in top[:10]]:
        for a in range(4):
            Ea = [0, 0, 0, 0]; Ea[a] = 1
            # vec(W * E_a): W*E_a has column a.2 equal to W column a.1? compute directly
            p1, p2 = divmod(a, 2)
            WE = [0, 0, 0, 0]
            for i0 in range(2):
                WE[2 * i0 + p2] = W[2 * i0 + p1]
            Ymax = max(Ymax, abs(bil(WE, v)))
    print(f'data Y max 8 p |bil| bits {bits(8*pmax*Ymax)}')
    # dump estimate: main block 4mT x 4mT, entries |E| = |-L +- A/2| ~ Lodd for i != j
    nmain = (4 * mT) * (4 * mT) // 2 - 8 * mT
    dig = math.log10(2) * bits(Lodd)
    idxdig = 2 * len(str(50 * mT + 52)) + 3
    est = nmain * (dig + idxdig)
    print(f'main-block nonzeros above diag {nmain}; decimal digits/entry {dig:.0f}; dump ~ {est/1e9:.2f} GB')
    # per-pair offset estimate: bits(E_ij) ~ max(bits(A_ij)) ~ nb_i + nb_j
    sb = sum(nb)
    pair_bits = ((sb * sb - sum(b * b for b in nb)) / 2 * 0 + (mT - 1) * sb) / (mT * (mT - 1) / 2)
    print(f'per-pair estimate: mean nb_i+nb_j over i<j = {2*sb/mT:.0f} bits (vs uniform {bits(Lodd)})')


main()
