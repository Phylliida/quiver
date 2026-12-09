import sympy as sp, re
exec(open('fricke_identity.py').read().split("print(")[0])  # reuse definitions (expr, r1..r3)
q, rem = sp.reduced(expr, [r1, r2, r3], a11,a12,a21,a22,e,f,g,k,u,w, order='grevlex')
assert rem == 0
def lean(p):
    s = str(sp.expand(p)).replace('**','^')
    for a,b in [('a11','A 0 0'),('a12','A 0 1'),('a21','A 1 0'),('a22','A 1 1'),('e','h 0 0'),('f','h 0 1'),('g','h 1 0'),('k','h 1 1')]:
        s = re.sub(r'\b'+a+r'\b', '('+b+')', s)
    return s
with open('cert_key.txt','w') as F:
    for i,qi in enumerate(q):
        F.write(f"Q{i+1}: " + lean(qi) + "\n")
print([len(lean(qi)) for qi in q])
