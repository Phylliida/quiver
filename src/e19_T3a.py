import sys, itertools, time
sys.path.insert(0, 'src')
from e19_axis import *
for name, q in (("FN Q ", (1,2,-2,0,-2,2)), ("FN Q'", (-1,2,0,0,-2,-2))):
    B = mat_from_tuple(q, 4)
    print(name, q, "acyclic" if is_acyclic(B) else "cyclic")
    cls = {}
    for o in itertools.permutations(range(4)):
        U = companion(B, list(o)); t0 = time.time()
        st = sign_test(U)
        out = []
        for rel in (-1, 1):
            r = bo(U, rels=(rel,), maxsteps=3000)
            if r is None: out.append('noaxis')
            elif 'B' in r: out.append(('tri', refl_class(r['B']), r['steps']))
            else: out.append((r['obtuse_nontri'], r['stuck'], r['timeout']))
        key = (bool(st), str(out[0][:2]), str(out[1][:2]) if out[1] != 'noaxis' else 'noaxis')
        cls.setdefault(key, []).append((o, round(time.time()-t0, 1)))
    for k, v in cls.items(): print("  sign", k[0], "| rel-1:", k[1], "| rel+1:", k[2], "| orders", len(v), v[:2])
