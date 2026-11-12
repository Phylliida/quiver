"""descent outcomes at every class of Lambda(B) and every grid value s (diagnostic step cap)."""
import sys, ast, time, signal
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/moonshots/classes/code'); sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as M
from transport import find_lambda, flip_class
def diag(B, cap=3000, tlim=60):
    n = len(B); lam0 = find_lambda(B); cls = flip_class(B, lam0)
    beta = max(abs(x) for r in B for x in r); _, E_cap = M.uniform_caps(n, beta)
    for c in cls:
        t = time.time(); od = M.ExactOrder(B, c['lam']); outs = []
        if od.type != 'wild': print(c['lam'], od.type); continue
        for s in od.grid():
            def h(*a): raise TimeoutError()
            signal.signal(signal.SIGALRM, h); signal.alarm(tlim)
            try: kind, G = M.descent(od, s, cap, E_cap)
            except TimeoutError: kind = 'TIME'
            signal.alarm(0); outs.append(kind)
        print(c['lam'], 'k', c['k'], ' '.join(o[:2] for o in outs), round(time.time() - t, 1), 's', flush=True)
if __name__ == '__main__':
    diag(M.from_upper(tuple(ast.literal_eval(sys.argv[1]))), int(sys.argv[2]) if len(sys.argv) > 2 else 3000)
