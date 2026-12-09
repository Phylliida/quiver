# Find the polynomial certificate for I_A(h B h) = kappa * tr(hB)^2 - (t^2-4), B = u A + w I commuting with A.
import sympy as sp
a11,a12,a21,a22,e,f,g,k,u,w = sp.symbols('a11 a12 a21 a22 e f g k u w')
A = sp.Matrix([[a11,a12],[a21,a22]]); h = sp.Matrix([[e,f],[g,k]])
I2 = sp.eye(2)
t = A.trace()
Ainv = sp.Matrix([[a22,-a12],[-a21,a11]]); hinv = sp.Matrix([[k,-f],[-g,e]])
B = u*A + w*I2
Y = h*B*h
IA = Y.trace()**2 + (A*Y).trace()**2 - t*Y.trace()*(A*Y).trace()
kappa = (A*h*Ainv*hinv).trace() - 2
rhs = kappa*((h*B).trace())**2 - (t**2-4)
expr = sp.expand(IA - rhs)
r1 = a11*a22 - a12*a21 - 1
r2 = e*k - f*g - 1
r3 = sp.expand(u**2 + t*u*w + w**2 - 1)
G = sp.groebner([r1,r2,r3], a11,a12,a21,a22,e,f,g,k,u,w, order='grevlex')
print("reduces to zero mod ideal:", G.reduce(expr)[1] == 0)
q, rem = sp.reduced(expr, [r1, r2, r3], a11,a12,a21,a22,e,f,g,k,u,w, order='grevlex')
print("remainder w.r.t. original relations:", sp.simplify(rem))
for i,qi in enumerate(q):
    print(f"q{i+1} =", sp.factor(qi))
