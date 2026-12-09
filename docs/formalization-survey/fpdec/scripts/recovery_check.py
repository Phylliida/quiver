from math import gcd
from collections import defaultdict
N=400
d=defaultdict(list)
for a in range(2,N):
    for b in range(2,a+1):
        g=gcd(a,b); mu=(a-1)*(b-1)
        o = 2*(a+b)//g if b>=3 else a+2
        if mu <= 2*N: d[(mu,o)].append((a,b))
bad=[(k,v) for k,v in d.items() if len(v)>1]
print(len(bad)); print(sorted(bad)[:20])
