import sympy as sp
a11,a12,a21,a22,e,f,g,k = sp.symbols('a11 a12 a21 a22 e f g k')
X = sp.Matrix([[a11,a12],[a21,a22]]); Y = sp.Matrix([[e,f],[g,k]])
Xi = sp.Matrix([[a22,-a12],[-a21,a11]]); Yi = sp.Matrix([[k,-f],[-g,e]])
expr = sp.expand((X*Y).trace()*(X*Yi).trace() - (X.trace()**2 + Y.trace()**2 - 2 - (X*Y*Xi*Yi).trace()))
r1 = a11*a22 - a12*a21 - 1; r2 = e*k - f*g - 1
q, rem = sp.reduced(expr, [r1, r2], a11,a12,a21,a22,e,f,g,k, order='grevlex')
print("rem", sp.simplify(rem)); print("q1 =", sp.factor(q[0])); print("q2 =", sp.factor(q[1]))
