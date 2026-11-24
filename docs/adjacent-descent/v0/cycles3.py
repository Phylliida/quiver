"""sig(1,2) rank-3 frames: count tau-pattern transitions P2<->P3 along first-found runs, random psi with an
isotropic zero, random start (x,y,z) with C<=0. Also hill-climb psi to maximize #transitions."""
import sys, random
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/v0')
from mpmath import mp, mpf
import ff

def pattern(G):
    s = [1, 1 if G[0][1] > 0 else -1, 1 if G[0][2] > 0 else -1]
    return {(1,1,1):'P1',(1,1,-1):'P2',(1,-1,-1):'P3',(1,-1,1):'P4'}[tuple(s)]

def trans(U, psi, cap=500):
    C = [[-v for v in e] if ff.ht(e, psi) < 0 else e for e in ([1,0,0],[0,1,0],[0,0,1])]
    seq = []
    for st in range(cap):
        p = pattern(ff.gram(C, U))
        if not seq or seq[-1] != p: seq.append(p)
        out = ff.first_found(C, psi, U)
        if out is None: return seq, st
        C = out
    return seq, cap

def iso_ok(p, A):
    k1 = [p[1], -p[0], 0]; k2 = [p[2], 0, -p[0]]
    f = lambda u, v: sum(u[i]*A[i][j]*v[j] for i in range(3) for j in range(3))
    return f(k1,k1)*f(k2,k2) - f(k1,k2)**2 < 0

if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1])); mp.dps = 40
    trip = [(3,3,3),(3,3,6),(3,6,15),(3,4,3),(4,4,4),(3,5,5),(5,5,5),(6,6,6),(3,15,6)]
    best = (0, None)
    hist = {}
    for (x,y,z) in trip:
        U = [[1,x,y],[0,1,z],[0,0,1]]; A = [[U[i][j]+U[j][i] for j in range(3)] for i in range(3)]
        for t in range(int(sys.argv[2])):
            while True:
                q = [rng.gauss(0,1) for _ in range(3)]
                if iso_ok(q, A): break
            seq, st = trans(U, [mpf(c) for c in q])
            nt = sum(1 for i in range(1, len(seq)) if {seq[i-1], seq[i]} == {'P2','P3'})
            hist[nt] = hist.get(nt, 0) + 1
            # hill climb
            cur = (nt, q)
            for it in range(int(sys.argv[3])):
                q2 = [c + rng.gauss(0, 0.3/(1+it/20)) for c in cur[1]]
                if not iso_ok(q2, A): continue
                seq2, st2 = trans(U, [mpf(c) for c in q2])
                nt2 = sum(1 for i in range(1, len(seq2)) if {seq2[i-1], seq2[i]} == {'P2','P3'})
                if nt2 >= cur[0]: cur = (nt2, q2)
            if cur[0] > best[0]: best = (cur[0], ((x,y,z), cur[1])); print('best', best, flush=True)
    print('hist(random)', hist, 'best after climb', best)
