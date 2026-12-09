import sys, pickle
sys.path.insert(0, '.')
from certlib import *
D = pickle.load(open('enum_data.pkl', 'rb'))
reps = D['reps']
certs = {}; use4 = {}
for k in range(2, 7):
    use4[k] = k >= 4
    targets = [Target(R) for R in reps[k + 1]]
    certs[k] = []
    for R in reps[k]:
        S = survivors4(R) if use4[k] else survivors(R)
        certs[k].append([(col, cert_for(ext(R, col), targets)) for col in S])
    print('certs', k, [len(L) for L in certs[k]], flush=True)
D['certs'] = certs; D['use4'] = use4
pickle.dump(D, open('enum_data2.pkl', 'wb'))
