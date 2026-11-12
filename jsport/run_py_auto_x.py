# rust/tests/run_py_auto.py with one more test knob: MA_AUTO_SKIP may also contain 'select', which makes SELECT
# inconclusive so that orders='auto' runs its fallback class search (monkeypatching only; the solver is not modified).
#   python3 run_py_auto_x.py CASES [ORDERS=auto] [TIMEOUT_PER_CASE]
import sys, os, runpy
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic as _M
if 'select' in os.environ.get('MA_AUTO_SKIP', '').split(','): _M._select = lambda *a, **k: None
RUN = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'rust', 'tests', 'run_py_auto.py')
sys.argv = [RUN] + sys.argv[1:]
runpy.run_path(RUN, run_name='__main__')
