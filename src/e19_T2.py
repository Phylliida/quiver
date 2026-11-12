import sys, random, itertools
sys.path.insert(0, 'src')
from e19_axis import *

def st_order(C, U0):
    n = len(C); G = mul(mul(tr(C), U0), C)
    return tri_order(G), G

def T2(trials=60, steps=10, seed=3, ns=(4,), W=(2, 3, 5), allorders=True):
    rnd = random.Random(seed)
    st = dict(inst=0, order_ok=0, sign_ok=0, bo_ok=0, class_ok=0, other_sign=0, other_bo=0, other_bo_same=0, other_both=0, others=0, maxsteps=0)
    for t in range(trials):
        n = rnd.choice(ns); B0 = rand_acyclic(n, rnd.choice(W), rnd)
        U0 = companion(B0, list(range(n)))
        if axis_data(U0) is None: continue
        cls0 = refl_class(B0)
        B = [r[:] for r in B0]; C = ident(n); last = -1
        for s in range(rnd.randint(1, steps)):
            k = rnd.choice([x for x in range(n) if x != last]); last = k
            B, C = mutate_ext(B, C, k)
        if max(abs(x) for r in B for x in r) > 10**12: continue
        st['inst'] += 1
        sigma, G = st_order(C, U0)
        if sigma is None: print("no S-T order?!", tuple_from_mat(B0)); continue
        U = companion(B, sigma)
        Gs = [[G[sigma[a]][sigma[b]] for b in range(n)] for a in range(n)]
        if Gs == U: st['order_ok'] += 1
        sres = sign_test(U)
        if sres: st['sign_ok'] += 1
        else: print("SIGN TEST FAILS on S-T order", tuple_from_mat(B0), tuple_from_mat(B), sigma)
        r = bo(U)
        if r and 'B' in r:
            st['bo_ok'] += 1; st['maxsteps'] = max(st['maxsteps'], r['steps'])
            if refl_class(r['B']) == cls0: st['class_ok'] += 1
            else: print("CLASS MISMATCH", tuple_from_mat(B0), tuple_from_mat(B), sigma)
        else: print("BO FAILS on S-T order", tuple_from_mat(B0), tuple_from_mat(B), sigma, r)
        if allorders:
            for o in itertools.permutations(range(n)):
                o = list(o)
                if o == sigma: continue
                st['others'] += 1
                Uo = companion(B, o); so = sign_test(Uo); ro = bo(Uo)
                f1 = bool(so); f2 = bool(ro and 'B' in ro)
                st['other_sign'] += f1; st['other_bo'] += f2; st['other_both'] += (f1 and f2)
                if f2 and refl_class(ro['B']) == cls0: st['other_bo_same'] += 1
    print("T2", st)

if __name__ == '__main__':
    T2()
