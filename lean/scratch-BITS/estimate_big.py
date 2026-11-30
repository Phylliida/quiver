import sys, os, random, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from variants import *
random.seed(1)
Qn, nS = 212, 2
delta = {}
for q in range(Qn):
    for s in range(nS):
        delta[(q, s)] = (random.randrange(nS), random.choice('LR'), random.randrange(Qn))
delta[(Qn - 1, 0)] = None; delta[(Qn - 1, 1)] = None
for cfg in ['binM,append,g01h', 'binM,append,sanov']:
    pow_, order, lk = cfg.split(',')
    P = make_pres(Qn, nS, delta, pow_, order)
    Ma, Mt, gens = letters(lk)
    rels = P['rels']; r = len(rels); mT = 8 * (1 + r)
    rb = [max(bits(z) for z in word_mat(two_gen(w), Ma, Mt)) for w in rels]
    mean_rel = sum(rb) / r
    pairs = mT * (mT - 1) / 2
    # mean bits(A_ij) ~ 2 * mean normal bits (Antihydra: 657 vs 686)
    meanA = 2 * mean_rel
    main = 8 * pairs * (meanA * math.log10(2) + 1 + 14) + 8 * pairs * 15
    if fr := (cfg.startswith('none')):
        main = 16 * pairs * ((2 * max(rb)) * math.log10(2) + 15)
    print(f'{cfg}: N={50*mT+52} mT={mT} r={r} mean relator bits {mean_rel:.0f} max {max(rb)}; main-block ~ {main/1e12:.2f} TB')
