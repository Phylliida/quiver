import sys, ast; sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
import core
U = ast.literal_eval(sys.argv[1]); k = int(sys.argv[2]); s = sys.argv[3]; Ds = tuple(int(x) for x in sys.argv[4].split(',')); cap = int(sys.argv[5])
out, v = core.ladder(U, s, Ds=Ds, cap=cap, kblock=k)
print('s=%s' % s, core.summarize(out, v), [(D, i.get('first_out'), i['n_out'], i['zero']) for D, i in out], flush=True)
