import json, numpy as np, sys
from fractions import Fraction as F
pats=json.load(open(sys.argv[1]))
L=[1,1,0,-1,-1,-1,-1,-1,0,1,1]  # x^10+x^9-x^7-...+x+1 (coeff high->low)
r=[z.real for z in np.roots(L) if abs(z.imag)<1e-12 and z.real>1][0]
aL=np.sqrt(r+2+1/r)
print("lambda_L",r,"alpha_L",aL,"alpha-2",aL-2, "1/150",1/150)
for name,B in pats.items():
    C=np.array(B,float); A=2*np.eye(len(B))-C
    ev,V=np.linalg.eigh(A); rho=ev[-1]; v=np.abs(V[:,-1])
    print(name,len(B),"rho",rho,"rho-2",rho-2)
