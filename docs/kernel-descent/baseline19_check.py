"""Exact checks of the prover's four-batch 19-vertex baseline (improved-gadget-3.txt lines 18326-18890)."""
from fractions import Fraction as Fr
Ch = [[0,12,30,14],[12,0,12,12],[30,12,0,30],[14,12,30,0]]
def refl_cov(q, i):
    r = list(q); r[i] = -q[i]
    for j in range(4):
        if j != i: r[j] = q[j] + Ch[i][j]*q[i]
    return tuple(r)
def escape(q):
    for i in range(4):
        if q[i] == 0: continue
        if all(j == i or (q[j]*q[i] < 0 and abs(q[j]) > abs(q[i])) for j in range(4)): return True
    return False
q0 = (0,1,-372,0); names = "ABCD"
states = {q0: "q0"}; frontier = [q0]; table = {}
while frontier:
    q = frontier.pop()
    for i in range(4):
        r = refl_cov(q, i)
        if escape(r): table[(states[q], names[i])] = "-"; continue
        if r not in states: states[r] = f"q{len(states)}"; frontier.append(r)
        table[(states[q], names[i])] = states[r]
print("non-escape states:", len(states)); [print(" ", v, k) for k, v in states.items()]
for s in sorted(set(v for v in states.values())):
    print(" ", s, [table[(s, n)] for n in names])
# escape lemma needs min interaction weight >= ... ; record min weight
print("min hidden weight:", min(Ch[i][j] for i in range(4) for j in range(4) if i != j))
# visible side
def mm(A,B): return [[sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
def inv(A): return [[A[1][1],-A[0][1]],[-A[1][0],A[0][0]]]
def neg(A): return [[-x for x in r] for r in A]
I=[[1,0],[0,1]]; J=[[0,1],[-1,0]]; T=[[1,-4],[0,1]]
G = mm(mm(mm(J,T),inv(J)),inv(T)); print("G =", G)
Gi = inv(G); normals = [I, J, Gi, T]
def rn(g, x): return neg(mm(mm(g, inv(x)), g))   # r_g applied to a normal x (adj = inv for det 1)
def same(a, b): return a == b or a == neg(b)
L_normal = rn(J, rn(I, Gi)); M_normal = rn(J, rn(T, Gi))
print("L=BACAB normal ~ G:", same(L_normal, G), " M=BDCDB normal ~ T^-2 G^-1:", same(M_normal, mm(mm(inv(T),inv(T)),Gi)))
def tr(A): return A[0][0]+A[1][1]
Gam = [[tr(mm(inv(a), b)) for b in normals] for a in normals]; print("Gamma =", Gam)
def det(M):
    M=[[Fr(x) for x in r] for r in M]; n=len(M); d=Fr(1)
    for c in range(n):
        p=next((r for r in range(c,n) if M[r][c]!=0),None)
        if p is None: return 0
        if p!=c: M[c],M[p]=M[p],M[c]; d=-d
        d*=M[c][c]
        for r in range(c+1,n):
            f=M[r][c]/M[c][c]; M[r]=[a-f*b for a,b in zip(M[r],M[c])]
    return d
print("det Gamma =", det(Gam))
E = [[0,0,6,6,6,24,6,-8],[0,0,-6,6,24,6,-8,6],[-6,6,0,0,-6,-6,8,-4],[-6,-6,0,0,6,-6,-4,8],
     [-6,-24,6,-6,0,0,14,-16],[-24,-6,6,6,0,0,16,14],[-6,8,-8,4,-14,-16,0,0],[8,-6,4,-8,16,-14,0,0]]
print("skew:", all(E[i][j] == -E[j][i] for i in range(8) for j in range(8)), " det E =", det(E))
ok = True
for a in range(4):
    for b in range(4):
        if a == b: continue
        c, g = Ch[a][b], Gam[a][b]
        want = [[(c-g)//2, (c+g)//2], [(c+g)//2, (c-g)//2]]
        got = [[abs(E[2*a+x][2*b+y]) for y in range(2)] for x in range(2)]
        ok &= (got == want)
print("|E_ij| = (1/2)[[c-G, c+G],[c+G, c-G]] for all batch pairs:", ok)
h = (0,2,-744,0); v = (40,372,1,40)
print("selector charge h.v =", sum(x*y for x,y in zip(h,v)))
