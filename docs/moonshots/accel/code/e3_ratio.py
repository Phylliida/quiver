"""E3: per-step height ratios h_i'/h_i of the single steps of acc (float exploration), on E1/E2 worst instances."""
import sys, json
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/accel/code')
import alib, e2_deep, e1_adv, random
import mutation_acyclic as M
import mpmath as mp

def ratios(U, Phi):
    a = alib.acc_f(U, Phi, trace=True)
    # replay single steps with heights
    n = len(U); S = M.sym(U); G = M.identity(n); Hs = list(Phi)
    for i in range(n):
        if Hs[i] < 0: G[i] = [-x for x in G[i]]; Hs[i] = -Hs[i]
    Gs = M.mat_mul(M.mat_mul(G, S), M.transpose(G))
    out = []
    for t in a['trace']:
        if t[0] == 's':
            i, j, al, e = t[1]
            hv = e * (Hs[i] - al * Hs[j]); out.append((float(hv / Hs[i]), i, j, al, e, float(Hs[j] / Hs[i])))
            G[i] = [e * (G[i][k] - al * G[j][k]) for k in range(n)]; Hs[i] = hv
            for k in range(n):
                if k != i: Gs[i][k] = e * (Gs[i][k] - al * Gs[j][k]); Gs[k][i] = Gs[i][k]
        else:
            p, m, pat = t[1], t[2], t[3]
            E = M.identity(n)
            for (x, y, c, d) in pat: E = M.mat_mul(alib.elem(n, x, y, c, d), E)
            Nm = [[E[r][s] - (r == s) for s in range(n)] for r in range(n)]
            Em = [[(r == s) + m * Nm[r][s] for s in range(n)] for r in range(n)]
            G = M.mat_mul(Em, G); Hs = [sum(Em[r][s] * Hs[s] for s in range(n)) for r in range(n)]
            Gs = M.mat_mul(M.mat_mul(Em, Gs), M.transpose(Em)); out.append(('jump', p, m))
    return a, out

if __name__ == '__main__':
    src, seeds = sys.argv[1], [int(x) for x in sys.argv[2:]]
    mod = e2_deep if 'e2' in src else e1_adv
    for seed in seeds:
        rng = random.Random(seed)
        if mod is e2_deep: n, B0, path = mod.make(rng)
        else: kind, n, B0, path = mod.make(rng)
        inst = alib.instance(B0, path); sp = inst['sp']
        for s, Phi in alib.phis(sp)[:2]:
            a, out = ratios(sp.U, Phi)
            rs = [o[0] for o in out if o[0] != 'jump']
            print('seed', seed, 'n', n, 'it', a['it'], 'jumps', a['jumps'],
                  'ratio>0.9:', sum(1 for r in rs if r > 0.9), 'ratio>0.5:', sum(1 for r in rs if r > 0.5), 'of', len(rs))
            print('  ', [round(o[0], 3) if o[0] != 'jump' else o for o in out])
