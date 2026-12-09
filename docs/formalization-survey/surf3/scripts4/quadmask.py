import sys, itertools, pickle
sys.path.insert(0, '.')
from certlib import *
D = pickle.load(open('enum_data.pkl', 'rb'))
S = set()
def qidx(M):
    e = [M[0][1], M[0][2], M[1][2], M[0][3], M[1][3], M[2][3]]
    return sum((x + 2) * 5 ** p for p, x in enumerate(e))
for R in D['reps'][4]:
    for C in mclass(R):
        for p in itertools.permutations(range(4)):
            S.add(qidx(relabel(C, p)))
mask = sum(1 << t for t in S)
print(len(S))
open('quadmask.txt', 'w').write(str(mask))
