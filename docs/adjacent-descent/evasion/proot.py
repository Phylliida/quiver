"""For a block G (upper entries list), list the norm-2 vectors of the lattice P cap Z^k (P = Im(1-c_G)),
and whether each could be a real root of the block (mod-2 orbit of the e_i under reflections)."""
import sys, itertools, sympy
sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/adjacent-descent/evasion')
from iso_block import block_from

def mod2_orbit(A):
    n = len(A); orb = set(); stack = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    while stack:
        v = stack.pop()
        if v in orb: continue
        orb.add(v)
        for i in range(n):
            al = sum(A[i][k] * v[k] for k in range(n)); w = list(v); w[i] = (w[i] - al) % 2; stack.append(tuple(w))
    return orb

def p_lattice(G):
    k = len(G); Gm = sympy.Matrix(G); A = Gm + Gm.T; c = -Gm.inv() * Gm.T
    P = (sympy.eye(k) - c).columnspace()
    Pm = sympy.Matrix.hstack(*P).T  # rows span P_Q
    # saturate: integral basis of P_Q cap Z^k via Hermite normal form of kernel-of-kernel
    K = Pm.nullspace()  # vectors x with Pm x = 0 -> annihilator in Q^k (as columns)
    Km = sympy.Matrix.hstack(*K).T if K else sympy.zeros(0, k)
    # P_Q cap Z^k = {v in Z^k : Km v = 0}; integer kernel basis via smith/LLL-free approach:
    from sympy.matrices.normalforms import hermite_normal_form
    Kint = Km * sympy.lcm([x.q for x in Km]) if Km.shape[0] else Km
    # integer nullspace: use sympy's nullspace then clear denominators and saturate by brute force
    basis = [v * sympy.lcm([x.q for x in v]) for v in Kint.nullspace()] if Km.shape[0] else [sympy.eye(k)[:, i] for i in range(k)]
    return A, basis

def norm2_in_P(G, box=3):
    A, basis = p_lattice(G); k = len(G); r = len(basis)
    out = set()
    for co in itertools.product(range(-box, box + 1), repeat=r):
        if all(c == 0 for c in co): continue
        v = sum((co[i] * basis[i] for i in range(r)), sympy.zeros(k, 1))
        g = sympy.gcd(list(v))
        if g != 1 and g != -1:
            # could be a multiple of a primitive vector of P cap Z^k that we miss; include primitive version
            v = v / g
            if not all(x.is_integer for x in v): continue
        if (v.T * A * v)[0] == 2:
            t = tuple(int(x) for x in v)
            if tuple(-x for x in t) not in out: out.add(t)
    return A, out

if __name__ == '__main__':
    import ast
    for line in open(sys.argv[1]):
        if 'GOOD' not in line: continue
        vals = ast.literal_eval(line.split('G ')[1].split(' per')[0])
        k = int((1 + (1 + 8 * len(vals)) ** 0.5) / 2)
        G = block_from(vals, k)
        A, vs = norm2_in_P(G)
        orb = mod2_orbit([[int(A[i, j]) for j in range(k)] for i in range(k)])
        maybe = [v for v in vs if tuple(x % 2 for x in v) in orb]
        print(vals, 'norm2 in P:', len(vs), 'possible roots:', len(maybe), maybe[:4], 'CLEAN' if not maybe else '', flush=True)
