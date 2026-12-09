"""Signed braid (Hurwitz) orbit of a 4x4 unipotent companion, reduced mod m, acting on Gram matrices.
sigma_i: (v_i, v_{i+1}) -> (s_{v_i}(v_{i+1}), v_i), s_v(x) = x - (chi(v,x)+chi(x,v)) v;  sigma_i^{-1}: -> (v_{i+1}, s_{v_{i+1}}(v_i));
rho_a: v_a -> -v_a.  Gram G_ab = chi(v_a, v_b).  New Gram = P^T G P for the step matrix P (columns = coefficients).
usage: python3 fn_modp_orbit.py m1 m2 ...   (tests whether U(fnB2, rev) mod m lies in the orbit of U(fnB1, rev) mod m)"""
import sys
n = 4
fnB1 = [[0,-2,-18,21],[2,0,-13,-9],[18,13,0,-6],[-21,9,6,0]]
fnB2 = [[0,-2,-9,23],[2,0,-15,-10],[9,15,0,-6],[-23,10,6,0]]
def companion_rev(B):
    R = [[B[n-1-i][n-1-j] for j in range(n)] for i in range(n)]
    return tuple(tuple(1 if i == j else (-R[i][j] if i < j else 0) for j in range(n)) for i in range(n))
def conj(G, P, m):
    # P^T G P mod m
    GP = [[sum(G[i][k]*P[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    return tuple(tuple(sum(P[k][i]*GP[k][j] for k in range(n)) % m for j in range(n)) for i in range(n))
def steps(G, m):
    out = []
    for i in range(n-1):
        c = (G[i][i+1] + G[i+1][i]) % m
        P = [[int(r == s) for s in range(n)] for r in range(n)]
        # sigma_i: new col i = v_{i+1} - c v_i ; new col i+1 = v_i
        P[i][i] = -c; P[i+1][i] = 1; P[i][i+1] = 1; P[i+1][i+1] = 0
        out.append(conj(G, P, m))
        # sigma_i^{-1}: new col i = v_{i+1}; new col i+1 = v_i - c v_{i+1}
        Q = [[int(r == s) for s in range(n)] for r in range(n)]
        Q[i][i] = 0; Q[i+1][i] = 1; Q[i][i+1] = 1; Q[i+1][i+1] = -c
        out.append(conj(G, Q, m))
    for a in range(n):
        D = [[(-1 if r == a else 1) * int(r == s) for s in range(n)] for r in range(n)]
        out.append(conj(G, D, m))
    return out
def orbit(U, m):
    s = tuple(tuple(x % m for x in r) for r in U)
    seen = {s}; st = [s]
    while st:
        G = st.pop()
        for H in steps(G, m):
            if H not in seen:
                seen.add(H); st.append(H)
    return seen
if __name__ == "__main__":
  U1, U2 = companion_rev(fnB1), companion_rev(fnB2)
  for m in map(int, sys.argv[1:]):
      O = orbit(U1, m)
      t = tuple(tuple(x % m for x in r) for r in U2)
      O2 = orbit(U2, m)
      print(m, 'orbit size', len(O), 'U2 in orbit:', t in O, 'orbit(U2) size', len(O2), flush=True)
