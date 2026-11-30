import itertools, ast, sys
import numpy as np
from fn_test import quiver, comp, lamtest
from braid_bfs import bfs
rows=[]
for f in ['batch1.log','batch2.log']:
    for line in open('/home/bepis/math/quiver-mutation/docs/adjacent-descent/impostor/'+f):
        if line.startswith('['):
            v=ast.literal_eval(line[:line.index(']')+1]); ans=line.split()[6]
            rows.append((v,ans))
bad=0
for v,ans in rows:
    B=quiver(v); passing=[]
    for s in itertools.permutations(range(4)):
        r=lamtest(comp(B,s))
        if r and r[0]=='pass': passing.append(s)
    found=None
    for s in passing:
        U,cnt=bfs(comp(B,s),12,maxstates=60000)
        if U is not None: found=s; break
    pred='YES' if found else 'NO'
    flag='' if pred==ans else '  <-- MISMATCH'
    if flag: bad+=1
    print(v,ans,'passing orders',len(passing),'acyclic via braid at',found,flag)
print('mismatches',bad,'of',len(rows))
