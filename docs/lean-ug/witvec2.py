exec(open('witvec.py').read().split('res = {}')[0])
def perron_witness(A):
    n = len(A); N = [[(2 if i == j else 0) - A[i][j] for j in range(n)] for i in range(n)]
    u = [1.0]*n
    for _ in range(20000):
        w = [sum(N[i][j]*u[j] for j in range(n)) + u[i] for i in range(n)]   # (N+I) for aperiodicity
        s = max(w); u = [x/s for x in w]
    for K in range(1, 100000):
        v = [max(1, round(K*x)) for x in u]
        if all(sum(A[i][j]*v[j] for j in range(n)) <= -1 for i in range(n)):
            return v
    return None
import json
out = {}
for name, A in pats.items():
    v = witness(A)
    n = len(A)
    ok = v is not None and all(x >= 1 for x in v) and all(sum(A[i][j]*v[j] for j in range(n)) <= -1 for i in range(n))
    if not ok:
        v = perron_witness(A)
        ok = v is not None and all(x >= 1 for x in v) and all(sum(A[i][j]*v[j] for j in range(n)) <= -1 for i in range(n))
    out[name] = {'A': A, 'v': v, 'ok': ok}
    if not ok or name.startswith('Dt') and ('int' in name):
        print(name, n, ok, max(v) if v else None, v)
print('all ok:', all(x['ok'] for x in out.values()), 'max entry:', max(max(x['v']) for x in out.values()))
json.dump(out, open('witvecs.json', 'w'))
