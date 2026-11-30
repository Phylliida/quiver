"""Cumulative before/after table (python3 -I -u table.py TM [label])."""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from variants import *

tm = sys.argv[1]
label = sys.argv[2] if len(sys.argv) > 2 else tm
configs = sys.argv[3].split(';') if len(sys.argv) > 3 else [
    'none,committed,committed,uniform,big',
    'none,committed,committed,pair,small',
    'none,committed,g01h,pair,small',
    'binM,append,g01h,pair,small',
    'nafM,append,g01h,pair,small',
    'binM,append,sanov,pair,small',
    # single reductions from the committed baseline
    'none,committed,g01h,uniform,big',
    'binM,append,committed,uniform,big',
]
Q, nS, delta = parse_bb(tm)
for cfg in configs:
    pow_, order, lk, fr, sc = cfg.split(',')
    pres = make_pres(Q, nS, delta, pow_, order)
    r = evaluate(pres, lk, fr, sc, verbose=False)
    print(f"| {label} | {cfg} | {r['N']} | {r['mT']} | {r['nb_max']} | {r['meanA_bits']:.0f} | {r['main_max_bits']} | "
          f"{r['p_bits']} | {r['tri_bits']} | {r['dataY_bits']} | {r['maxentry_bits']} | {r['total_GB']:.3g} |")
