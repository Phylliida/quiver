"""u1: search for infinite legal plays of the numbers game with bounded fired values (position cycles) on
small symmetric GCMs. Deterministic strategies (fire max / fire min positive / fire first positive); a repeated
position under a deterministic strategy means an infinite periodic play with bounded values.
usage: u1_cycles.py OUT"""
import sys, json, itertools, random

def fire(p, i, A):
    pi = p[i]; return tuple(p[k] - pi * A[i][k] for k in range(len(p)))

def gcm(r, ent):
    A = [[2] * r for _ in range(r)]; k = 0
    for a in range(r):
        for b in range(a + 1, r): A[a][b] = A[b][a] = -ent[k]; k += 1
    return A

def play(A, p, strat, maxsteps=4000, maxval=10 ** 6):
    seen = {p: 0}; t = 0; word = []
    while t < maxsteps:
        pos = [i for i in range(len(p)) if p[i] > 0]
        if not pos: return ('end', t, None)
        if strat == 'max': i = max(pos, key=lambda k: (p[k], -k))
        elif strat == 'min': i = min(pos, key=lambda k: (p[k], k))
        else: i = pos[0]
        p = fire(p, i, A); t += 1; word.append(i)
        if max(abs(x) for x in p) > maxval: return ('grow', t, None)
        if p in seen:
            return ('cycle', t, (seen[p], word[seen[p]:]))
        seen[p] = t
    return ('long', t, None)

if __name__ == '__main__':
    out = open(sys.argv[1], 'w'); rng = random.Random(1)
    res = {}
    for r in [3, 4]:
        ents = list(itertools.product(range(0, 4), repeat=r * (r - 1) // 2))
        for ent in ents:
            A = gcm(r, ent)
            for trial in range(300):
                p = tuple(rng.randint(-6, 6) for _ in range(r))
                for strat in ['max', 'min', 'first']:
                    kind, t, cyc = play(A, p, strat)
                    key = (r, ent, kind)
                    res[key] = res.get(key, 0) + 1
                    if kind in ('cycle', 'long'):
                        out.write(json.dumps(dict(r=r, ent=ent, p=p, strat=strat, kind=kind, t=t,
                                                  cyc=cyc)) + '\n')
    for key in sorted(res):
        if key[2] in ('cycle', 'long'): print(key, res[key])
