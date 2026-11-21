"""Compare local descent rules with the BFS-optimal number of moves on the dataset instances."""
import sys, json
sys.path.insert(0, '/home/bepis/math/quiver-mutation/user-impl/dataset')
exec(open('/home/bepis/math/quiver-mutation/user-impl/dataset/gen_dataset.py').read().split('count, seed, outp')[0])

def depth_fn(U, Pi):
    n = len(U); A = [[U[i][j] + U[j][i] for j in range(n)] for i in range(n)]
    bil = lambda x, y: sum(x[i] * A[i][j] * y[j] for i in range(n) for j in range(n))
    Pis = [tuple(p) for p in Pi]
    def dp(g):
        g = list(g); d = 1
        for _ in range(10000):
            if tuple(g) in Pis: return d
            p = next((p for p in Pi if bil(g, p) > 0), None)
            if p is None: return None
            a = bil(g, p); g = [g[k] - a * p[k] for k in range(n)]; d += 1
        return None
    return dp

def run(V0, U, ht, choose, cap=400):
    Vs = [list(v) for v in V0]; steps = 0
    while steps < cap:
        ms = moves_from_set(order_of(Vs, U), U, ht)
        if not ms: return steps
        m = choose(Vs, ms); Vs = [m['new'] if v == m['old'] else v for v in Vs]; steps += 1
    return None

if __name__ == '__main__':
  pass
R = [json.loads(l) for l in open('data_200.jsonl')] + [json.loads(l) for l in open('data_long_clean.jsonl')]
stats = {}
for r in R:
    U = r['U']; n = r['n']; s = mpf(2) ** (mpf(1) / (2 * (n + 1)))
    bv, err = RB.beacon(U, s); ht = lambda v, bv=bv: sum(v[k] * bv[k] for k in range(len(v)))
    V0 = r['start']; opt = r['len_shortest']; Pi = r['end']; dp = depth_fn(U, Pi)
    D = lambda Vs: sum(dp(v) for v in Vs)
    rules = {
        'greedy_height': lambda Vs, ms: max(ms, key=lambda m: m['h_old'] - m['h_new']),
        'greedy_relative': lambda Vs, ms: max(ms, key=lambda m: 1 - m['h_new'] / m['h_old']),
        'depth_greedy': lambda Vs, ms: max(ms, key=lambda m: (dp(m['old']) - dp(m['new']), m['h_old'] - m['h_new'])),
        'lookahead2': None,
    }
    def la2(Vs, ms):
        best = None
        for m in ms:
            W = [m['new'] if v == m['old'] else v for v in Vs]
            ms2 = moves_from_set(order_of(W, U), U, ht)
            val = (m['h_old'] - m['h_new']) + (max((x['h_old'] - x['h_new']) for x in ms2) if ms2 else 1e9)
            if best is None or val > best[0]: best = (val, m)
        return best[1]
    rules['lookahead2'] = la2
    for name, ch in rules.items():
        L = run(V0, U, ht, ch)
        st = stats.setdefault(name, [0, 0, 0])
        st[0] += 1; st[1] += (L == opt); st[2] = max(st[2], (L - opt) if L is not None else 999)
print('rule: optimal in X of N, worst excess')
for name, (N, ok, worst) in stats.items(): print('%-16s %d/%d  worst excess %d' % (name, ok, N, worst))
