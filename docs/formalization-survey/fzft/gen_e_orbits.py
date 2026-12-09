from fractions import Fraction
def adjE(n,i,j): return (i+1==j and j+2<=n) or (i+4==n and j+1==n)
def Q(n): return [[1 if adjE(n,i,j) else (-1 if adjE(n,j,i) else 0) for j in range(n)] for i in range(n)]
def companion(B):
    n=len(B); return [[1 if a==b else (-B[a][b] if a<b else 0) for b in range(n)] for a in range(n)]
def matmul(A,B): return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def inv_unitri(U):
    n=len(U); X=[[0]*n for _ in range(n)]
    for col in range(n):
        for i in reversed(range(n)):
            X[i][col]=int(i==col)-sum(U[i][k]*X[k][col] for k in range(i+1,n))
    return X
def T(A): return [list(r) for r in zip(*A)]
def mv(A,v): return [sum(A[i][k]*v[k] for k in range(len(v))) for i in range(len(A))]
def lv(v): return "![" + ", ".join(str(x) for x in v) + "]"
out=[]
for n in [6,7,8]:
    B=Q(n); U=companion(B); Ui=inv_unitri(U)
    Phi=[[-x for x in r] for r in matmul(Ui,T(U))]
    P=[mv(T(Ui),[int(k==i) for k in range(n)]) for i in range(n)]
    negP=[[-x for x in p] for p in P]
    out.append(f"/-- The classes `[P_j]` of `E_{n}`. -/\ndef EP{n} : Fin {n} → Vec {n} :=\n  ![" + ",\n    ".join(lv(p) for p in P) + "]\n")
    for i in range(n):
        v=P[i]; orb=[v]
        while True:
            v=mv(Phi,v); orb.append(v)
            if v in negP: break
        K=len(orb)-1
        j=negP.index(v)
        out.append(f"/-- The `Φ`-orbit of `[P_{i}]` in `E_{n}`. -/\ndef EL{n}_{i} : Fin {K+1} → Vec {n} :=\n  ![" + ",\n    ".join(lv(x) for x in orb) + "]\n")
        out.append(f"theorem rr_dynE{n}_{i} : rr (dynE {n}) {i} = {K+1} :=\n  rr_of_orbit (dynE_isSkew {n}) (dynE_upper {n}) (posDef_dynE (by norm_num)) {i} {K} (EL{n}_{i}) (EP{n})\n    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨{j}, by decide⟩\n")
open("/tmp/fzcount/e_data.lean","w").write("\n".join(out))
print(len("\n".join(out)))
