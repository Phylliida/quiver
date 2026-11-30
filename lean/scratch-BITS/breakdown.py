import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from variants import *
tm = sys.argv[1]; pow_, order, lk = sys.argv[2].split(',')
Q, nS, delta = parse_bb(tm)
P = make_pres(Q, nS, delta, pow_, order)
Ma, Mt, gens = letters(lk)
rels = P['rels']; n = P['n']
E = sum(1 for nm in P['names'] if isinstance(nm, tuple) and nm[0] in ('X','Y','XM','YM'))
def cls(i):
    if i == 0: return 'xy'
    if i <= E: return 'def'
    i2 = i - E
    if i2 <= 3*n: return ['T','X','Y'][(i2-1)%3]
    return 'kc'
from collections import defaultdict
st = defaultdict(list)
for i, w in enumerate(rels):
    m = word_mat(two_gen(w), Ma, Mt)
    st[cls(i)].append((len(w), max(bits(z) for z in m)))
tot = sum(b for v in st.values() for _, b in v)
for c, v in st.items():
    print(f'{c:4s}: {len(v):3d} rels, orig letters mean {sum(l for l,_ in v)/len(v):5.1f}, bits mean {sum(b for _,b in v)/len(v):6.0f}, max {max(b for _,b in v)}, share {sum(b for _,b in v)/tot:.2f}, bits/letter {sum(b for _,b in v)/sum(l for l,_ in v):.1f}')
print('total relator bits', tot, 'k', P['k'], 'r', len(rels))
