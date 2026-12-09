"""Same mod-m Hurwitz orbit test for census tuples (identity order). usage: census_modp_orbit.py a1,..,a6 b1,..,b6 m1 m2 ..."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fn_modp_orbit import orbit
def U(a): return [[1,-a[0],-a[1],-a[2]],[0,1,-a[3],-a[4]],[0,0,1,-a[5]],[0,0,0,1]]
a = [int(x) for x in sys.argv[1].split(',')]; b = [int(x) for x in sys.argv[2].split(',')]
for m in map(int, sys.argv[3:]):
    O = orbit(U(a), m); t = tuple(tuple(x % m for x in r) for r in U(b))
    print(m, len(O), t in O, flush=True)
