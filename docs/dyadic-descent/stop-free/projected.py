"""Plane descent with projected mass and wall-window tests (PROJECTION.md).

No stopping budget or coefficient box. Exact arithmetic in the same field
as the original heights. Use --simple for the short cofactor proof, or
--uniform for RANK-FREE.md. Use --shadow for the older energy tests as well.
"""
from pathlib import Path
import sys
import json
import argparse
sys.path.insert(0,str(Path(__file__).resolve().parent))
from uncapped import OnWall, ma, la, old, Stop, extension, sub


class Projected(OnWall):
    """Post-check columns. Pre-check the isotropic direction before division."""

    def start(self, A, F, q, f, root, sign, reverse_ties=False, shadow=False, uniform=False, simple=False):
        self.A, self.F = A, F
        self.include_shadow = shadow
        self.reduce = root.reduce
        self.log.update(timelike_checks=0, spacelike_checks=0,
                        gap_checks=0)
        prod = self.product
        if sign(q) <= 0:
            raise Stop('invalid spectral normalization')
        self.space_ceiling = q
        for _ in range(self.n-1):
            self.space_ceiling = prod(self.space_ceiling,[1,1])
        if simple:
            # short.tex: |A(v) F(v)| (1+rho)^(4n+4) >= q (rho-1)^2.
            factor = [1]
            for _ in range(4*self.n+4):
                factor = prod(factor,[1,1])
            self.space_factor = self.time_factor = factor
            self.space_floor = self.time_floor = prod(q,[1,-2,1])
        elif uniform:
            # RANK-FREE.md. Directly test K = A F / q, not R = K / f'.
            self.space_factor = root.reduce([0,1])
            self.space_floor = prod(q,[-1,1])
            self.time_factor = root.reduce([0]*7 + [16])
            self.time_floor = prod(q,[-1,5,-10,10,-5,1])
        else:
            # PROJECTION.md. S = rho^(n-1) (1+...+D^(n-1)), D = (rho+1)^2/rho.
            S, power = [1], [1]
            for _ in range(1,self.n):
                power = prod(power, [0,1])
                S = ma.padd(prod(S,[1,2,1]),power)
            scale = prod(q,ma.pderiv(f))
            if sign(scale) <= 0:
                raise Stop('invalid spectral normalization')
            self.space_factor = S
            self.space_floor = prod(power,scale)
            self.time_factor = ma.pscale(prod(prod(S, [1,4,6,4,1]),[0]*(self.n+2)+[1]),self.n**2)
            self.time_floor = prod(scale,[1,-2,1])
        # The inherited algorithm calls shadows on epoch entry. box=False
        # means beta is ignored. Self.h is never rounded or rescaled.
        self.initial = True
        return self.run([ma.padd(a,b) for a,b in zip(A,F)],sign,self.reduce,
                        beta=None,box=False,reverse_ties=reverse_ties)

    def product(self,x,y):
        return self.reduce(ma.pmul(x,y))

    def shadows(self,reduce):
        if self.initial:
            self.inside = [self.check_projection(x) for x in self.X]
            self.initial = False
        if self.include_shadow:
            super().shadows(reduce)

    def check_projection(self, v, isotropic=False):
        """Check projected mass, then return membership in the central window."""
        a, b = ma.lin(v,self.A), ma.lin(v,self.F)
        prod = self.product(a,b)   # q f'(rho) R(v,v)
        k = self.sgn(prod)
        if k > 0:
            self.log['timelike_checks'] += 1
            if self.sgn(sub(self.product(prod,self.time_factor),self.time_floor)) < 0:
                raise Stop('small timelike mass')
            return False
        if isotropic:
            raise Stop('gap is not timelike')
        if not k:
            raise Stop('projection on axis')
        self.log['spacelike_checks'] += 1
        pos = ma.pscale(prod,-1)
        if self.sgn(sub(self.product(pos,self.space_factor),self.space_floor)) < 0:
            raise Stop('small spacelike mass')
        if self.sgn(sub(self.space_ceiling,pos)) < 0:
            raise Stop('large spacelike mass')
        # One half-open Coxeter period straddling the height-zero line.
        # 1/rho <= |a|/|b| < rho, independent of simultaneous sign.
        s = self.sgn(a)
        return (s*self.sgn(self.reduce(ma.padd([0]+a,b))) >= 0 and
                s*self.sgn(self.reduce(ma.padd(a,[0]+b))) < 0)

    def cross(self,i,j):
        if self.G[i][j] == 2:
            x,y = self.shorter(i,j)
            if self.sgn(sub(self.h[y],self.h[x],2)) < 0:
                self.log['gap_checks'] += 1
                self.check_projection(sub(self.X[y],self.X[x]),isotropic=True)
        both = self.inside[i] and self.inside[j]
        before = self.X[i], self.X[j]
        restart = super().cross(i,j)
        for label,previous in zip((i,j),before):
            if self.X[label] is not previous:
                self.inside[label] = self.check_projection(self.X[label])
                # The old pair and a changed output give three distinct
                # root lines in a two-dimensional space, not three duals.
                if both and self.inside[label]:
                    raise Stop('three walls in one plane')
        return restart


def connected(B,log,detail,bits,anchor,reverse_ties,shadow,uniform,simple):
    if ma.is_acyclic(B):
        log['stop']='acyclic'
        return True
    k = la.cochain(B)
    S = la.evaluate(B,k,1)
    kind,last = la.branch(S)
    if last is not None:
        log.update(stop='game',last=last)
        return extension(B,last,log)
    if kind=='excess-corank':
        raise Stop(kind)
    data = la.polynomials(B,k)
    if not data:
        raise Stop('determinant')
    f,col = data
    log['polynomial'] = f
    root = ma.ExactOrder._spectral(f,dominance=False)
    if isinstance(root,str):
        raise Stop('real root')
    sign = old.Signs(root,bits,log).value
    switch = [sign(root.reduce(poly)) for poly in col]
    if 0 in switch:
        raise Stop('kernel support')
    n = len(B)
    edges = [(i,j) for i in range(n) for j in range(n)
             if i!=j and switch[i]*S[i][j]*switch[j]!=B[i][j]]
    order = ma.linear_extension(n,edges)
    if order is None:
        raise Stop('cyclic support')
    log.update(kernel_signs=switch,order=order)
    U = ma.companion(B,order)
    actual,matrices = ma.fl_adjugate(ma.coxeter(U))
    if actual!=f:
        raise Stop('pencil')
    # K(t)=-adj(tI-c)^T U. Any anchor can be chosen without knowing L.
    idx = anchor % n
    matrices.reverse()
    def entry(i,j):
        return root.reduce([-sum(R[t][i]*U[t][j] for t in range(j+1)) for R in matrices])
    A = [entry(i,idx) for i in range(n)]
    signs = list(map(sign,A))
    if 0 in signs or not any(ma.st_ok(U,[r*x for x in signs]) for r in (1,-1)):
        raise Stop('sign test')
    sigma = signs[idx]
    log.update(anchor=idx,kind='timelike' if sigma>0 else 'spacelike')
    F = [ma.pscale(entry(idx,i),sigma) for i in range(n)]
    q = ma.pscale(A[idx],sigma)
    return Projected(U,log,detail).start(A,F,q,f,root,sign,reverse_ties,shadow,uniform,simple)


def decide(B,traces=None,*,bits=16,detail=False,anchor=0,reverse_ties=False,shadow=False,uniform=False,simple=False):
    """Decide for skew integer B. Anchor is a slot modulo each component size."""
    ma.check_skew(B)
    if simple and uniform:
        raise ValueError("choose at most one alternative mass test")
    if type(bits)!=int or bits<1 or type(anchor)!=int:
        raise ValueError('require positive integer bits and integer anchor')
    for part in ma.components(B):
        submatrix = [[B[i][j] for j in part] for i in part]
        log = {'vertices':part}
        if traces is not None:
            traces.append(log)
        try:
            if not connected(submatrix,log,detail,bits,anchor,reverse_ties,shadow,uniform,simple):
                return False
        except Stop as err:
            log['stop'] = str(err)
            return False
    return True


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upper',action='store_true')
    options=parser.add_mutually_exclusive_group()
    options.add_argument('--uniform',action='store_true')
    options.add_argument('--simple',action='store_true')
    parser.add_argument('--shadow',action='store_true')
    parser.add_argument('--trace',action='store_true')
    parser.add_argument('--bits',type=int,default=16)
    parser.add_argument('--anchor',type=int,default=0)
    parser.add_argument('--reverse-ties',action='store_true')
    parser.add_argument('matrix')
    a=parser.parse_args()
    B=ma.from_upper([int(x) for x in a.matrix.split(',')]) if a.upper else json.loads(a.matrix)
    logs=[]
    print('YES' if decide(B,logs,detail=a.trace,bits=a.bits,anchor=a.anchor,reverse_ties=a.reverse_ties,shadow=a.shadow,uniform=a.uniform,simple=a.simple) else 'NO')
    if a.trace:
        def small(v):
            if isinstance(v,dict): return {k:small(x) for k,x in v.items()}
            if isinstance(v,(list,tuple)): return [small(x) for x in v]
            if isinstance(v,int) and v.bit_length()>2000: return hex(v)
            return v
        print(json.dumps(small(logs)))
