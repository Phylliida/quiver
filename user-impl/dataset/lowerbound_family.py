"""The writeup's lower-bound family (Prop. lowerbound): cyclic triangle b01 = k+2, b12 = 2, b20 = k
(k even), order (0,1,2) is a seed order; the descent needs about k/2 steps. Records first-found,
greedy and shortest lengths for k = 2..30 at the user's algebraic s."""
import sys, json
sys.path.insert(0, '/home/bepis/math/quiver-mutation/user-impl/dataset')
exec(open('/home/bepis/math/quiver-mutation/user-impl/dataset/gen_dataset.py').read().split('count, seed, outp')[0])
out = []
for k in range(2, 31, 2):
    B = [[0, k + 2, -k], [-(k + 2), 0, 2], [k, -2, 0]]
    U = S.companion(B, [0, 1, 2]); n = 3; s = mpf(2) ** (mpf(1) / 8)
    bv, err = RB.beacon(U, s)
    if err: out.append(dict(k=k, err=err)); continue
    ht = lambda v: sum(v[i] * bv[i] for i in range(n))
    V0 = [[int(i == j) for j in range(n)] for i in range(n)]; V0 = [[-x for x in v] if ht(v) < 0 else v for v in V0]
    ff, Vff = run_rule(V0, U, ht, 'first'); gr, Vgr = run_rule(V0, U, ht, 'greedy'); sp, Vsp, nst = bfs_shortest(V0, U, ht)
    Vend = order_of(Vff, U); G = [[chi(U, a, b) for b in Vend] for a in Vend]
    out.append(dict(k=k, B=B, len_first=len(ff), len_greedy=len(gr), len_shortest=len(sp) if sp else None,
                    certify_m=certify(U, Vend), first_found=ff))
    print(k, len(ff), len(gr), len(sp) if sp else None, flush=True)
json.dump(out, open('/home/bepis/math/quiver-mutation/user-impl/dataset/lowerbound_family.json', 'w'))
