"""SELECT's order (selected_order of selected_search.py) and NO-certification filters for B = U^T - U."""
import sys, ast, time
sys.path.insert(0, '/home/bepis/math/quiver-mutation'); sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent')
import mutation_acyclic as M
import user_v2_sim as S
from mpmath import mp, mpf
src = open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/selected_search.py').read()
exec(src.split('rank, count, seed, W')[0].split('mp.dps = 60')[1])
def BfromU(U):
    n = len(U); return [[U[j][i] - U[i][j] for j in range(n)] for i in range(n)]
if __name__ == '__main__':
    U = ast.literal_eval(sys.argv[1]); B = BfromU(U); n = len(B)
    print('B =', B)
    t0 = time.time()
    try: print('SELECT:', selected_order(B), '%.1fs' % (time.time() - t0), flush=True)
    except Exception as e: print('SELECT exc', type(e).__name__, e, flush=True)
    print('vortex:', M.vortex_filter(B), flush=True)
    print('subquiver:', M.subquiver_filter(B), flush=True)
    if len(sys.argv) > 2:
        t0 = time.time(); r = M.decide(B, verify=False); print('decide:', r.answer, '%.1fs' % (time.time() - t0), flush=True)
