# Rank-3 and higher-degree runs of sc_mi_check.run (coordinator sanity check, not a proof).
import sys
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/formalization-survey/coordinator-checks')
from sc_mi_check import run
D3 = int(sys.argv[1]) if len(sys.argv) > 1 else 5
D2 = int(sys.argv[2]) if len(sys.argv) > 2 else 8
cases = [('Markov', [[0, 2, -2], [-2, 0, 2], [2, -2, 0]]), ('acyclic A3-ish', [[0, 1, 1], [-1, 0, 1], [-1, -1, 0]]),
         ('wild acyclic', [[0, 2, 1], [-2, 0, 2], [-1, -2, 0]])]
for name, W in cases:
    for k in range(3):
        print(f'=== rank 3 {name}, k={k}, D={D3}'); sys.stdout.flush()
        out = run(W, k, D3)
        for key in ['supp g_s', '(1) A_s has e_k multiples', '(2) failures', '(4) mismatches on common monomials',
                    "(4) LHS nonzero outside N+_{s'}", '(4) RHS nonzero outside N+_s', '(4) #common compared',
                    '(5) mismatches', '(5) #compared', '(6) failures']:
            print('  ', key, ':', out[key])
        sys.stdout.flush()
for b in [1, 2, 3]:
    print(f'=== rank 2 b={b}, k=0, D={D2}'); sys.stdout.flush()
    out = run([[0, b], [-b, 0]], 0, D2)
    for key in ['(1) A_s has e_k multiples', '(2) failures', '(4) mismatches on common monomials', '(4) #common compared', '(5) mismatches', '(5) #compared', '(6) failures']:
        print('  ', key, ':', out[key])
    sys.stdout.flush()
