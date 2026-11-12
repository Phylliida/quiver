"""E2: affine-translation families: B0 acyclic containing an affine subquiver on S; apply the Coxeter element of the
subquiver (mutations at its sources in topological order) k times. Descent steps at the seed order vs k, beta."""
import sys, json
import dlib, fam
import mutation_acyclic as M

def family(B0, S, k):
    path = []
    for _ in range(k): path += list(S)   # S in topological order of B0[S]: each is a source of the subquiver in turn
    B, C = dlib.run_path(B0, path)
    return B, C, path

def measure_seed(B0, B, C, tag):
    sig = dlib.seed_order(B0, B, C); sp = dlib.Spec(B, sig)
    if sp.type != 'wild': return None
    res = []
    for s in sp.grid[1:]:
        Phi = sp.phi(s)
        if min(abs(x) for x in Phi) < dlib.mp.mpf(10) ** -40: continue
        st, G, H = dlib.descent_f(sp.U, Phi, N_cap=10 ** 6)
        a = dlib.analyse_end(sp.U, G); m = dlib.certify_small(sp.od, G, 3) if a['tri'] else None
        res.append((st['steps'], st['alphas'], a['tri'], m, a['maxC0']))
    return sp, res

CASES = {
  # name: (upper tuple of B0 (topological), S)
  'K2+1':   ((2, 1, 1), (0, 1)),              # 0=>1, 0->2, 1->2
  'K2+2':   ((2, 1, 0, 1, 1, 1), (0, 1)),
  'A2t+1':  ((1, 1, 1, 1, 0, 1), (0, 1, 2)),  # 0->1->2, 0->2 (affine A~2), 0->3, 2->3
  'A2t+1b': ((1, 1, 2, 1, 0, 0), (0, 1, 2)),  # 3 attached to 0 with weight 2 (wild)
  'A3t+1':  ((1, 0, 1, 1, 1, 0, 0, 1, 0, 1), (0, 1, 2, 3)),  # 0->1->2->3, 0->3 square (A~3), 4 attached
  'D4t+1':  None,
}

if __name__ == '__main__':
    for name, cs in CASES.items():
        if cs is None: continue
        up, S = cs; B0 = M.from_upper(list(up))
        assert M.is_acyclic(B0)
        print('==', name, up, 'S', S, flush=True)
        for k in [1, 2, 4, 8, 16, 32]:
            B, C, path = family(B0, S, k)
            if not M.is_connected(B): print(k, 'disconnected'); continue
            r = measure_seed(B0, B, C, name)
            if r is None: print(k, 'not wild'); continue
            sp, res = r
            beta = max(abs(x) for rr in B for x in rr)
            print('k=%2d len=%3d beta=%5d maxC=%4d acyclic=%s steps=%s m=%s tri=%s' % (k, len(path), beta,
                  max(abs(x) for rr in C for x in rr), M.is_acyclic(B), [x[0] for x in res], [x[3] for x in res],
                  all(x[2] for x in res)), flush=True)
