"""SURF5b: properties of min-non-dec quivers (orders 6, 7)."""
import sys, pickle, itertools
D = '/home/bepis/math/quiver-mutation/docs/formalization-survey/surf3/scripts5b/'
def props(S):
    n = len(S); N = [{j for j in range(n) if S[i][j]} for i in range(n)]
    r = {}
    r['twins'] = any(all(S[a][z] == S[b][z] for z in range(n) if z not in (a, b)) and S[a][b] == 0
                     for a, b in itertools.combinations(range(n), 2))
    r['antitwin0'] = any(all(S[a][z] == -S[b][z] for z in range(n) if z not in (a, b)) and S[a][b] == 0 and N[a]
                     for a, b in itertools.combinations(range(n), 2))
    r['double'] = any(abs(S[a][b]) == 2 for a in range(n) for b in range(n))
    r['val5'] = any(len(N[v]) >= 5 for v in range(n))
    r['in3'] = any(sum(1 for z in range(n) if S[z][v] > 0) >= 3 or sum(1 for z in range(n) if S[z][v] < 0) >= 3 for v in range(n))
    r['claw'] = any(all(S[x][y] == 0 for x, y in itertools.combinations(t, 2))
                    for v in range(n) for t in itertools.combinations(sorted(N[v]), 3))
    r['acyc'] = any(S[a][b] and S[b][c] and S[c][a] and not (S[a][b] == S[b][c] == S[c][a])
                    for a, b, c in itertools.combinations(range(n), 3))
    r['diamond'] = any(len(N[v] & N[w]) >= 2 for v in range(n) for w in N[v])
    return r
for m in (6, 7):
    try: L = pickle.load(open(D + f'minnd{m}.pkl', 'rb'))
    except Exception as e: print(m, 'missing'); continue
    tot = {}
    for S in L:
        for k, v in props(S).items(): tot[k] = tot.get(k, 0) + v
    print('order', m, 'count', len(L), tot)
    # LC failures only through hollow structure?
