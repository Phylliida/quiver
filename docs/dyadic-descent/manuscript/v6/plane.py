"""The on-wall variant: one algebraic height, possibly zero; no epsilon.

   python3 -I -B plane.py --upper --trace 12,-10,2
Vertex/slot names in trace output are zero-based. Components are processed
separately. See README.md for the relation to the paper and dependencies.
"""
from functools import cmp_to_key
from itertools import zip_longest
from pathlib import Path
import argparse
import json
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here/'backend' if (here/'backend').is_dir()
                       else here.parent.parent/'lazy'))
import lazy_descent as old

la, ma, Stop = old.l, old.ma, old.Stop


def sub(a, b, k=1):
    return [x-k*y for x, y in zip_longest(a,b,fillvalue=0)]


def quotient(a, d, sign, bits):
    """Exact floor for a>d>0. Doubling avoids searching all bits of the bound."""
    lo, hi = 1, 2
    while sign(sub(a,d,hi)) >= 0:
        if hi.bit_length() > bits:
            raise Stop('division range')
        lo, hi = hi, 2*hi
    while hi > lo+1:
        mid = (hi+lo)//2
        if sign(sub(a,d,mid)) >= 0:
            lo = mid
        else:
            hi = mid
    return lo


def box_bits(n, beta):
    """Upper bound on log2 J. Use a slightly larger power-of-two box."""
    d = (2*n*(1+beta)).bit_length()
    logD = 2*n*d
    logM = 2*n + 3*n*(5*n*logD)
    logL = 1 + n.bit_length() + logD + logM
    return 1 + logD + (n-1)*d + 2*logL


class OnWall(old.Basis):
    def run(self, heights, sign, beta, reverse_ties=False):
        self.test = sign
        self.reverse = reverse_ties
        self.limit = box_bits(self.n, beta)
        self.h = heights
        s = [self.sgn(h) for h in self.h]
        self.orient(s)
        self.h = [ma.pscale(h,-1) if k < 0 else h for h,k in zip(self.h,s)]
        self.frozen = {i for i,k in enumerate(s) if k == 0}
        self.log.update(initial_zeros=sorted(self.frozen), zeros=[],
                        unit_ties=0, divisions=[], stationary=0)
        while True:
            self.ref = self.h[:]
            self.priority = sorted(range(self.n), key=cmp_to_key(
                lambda i,j: self.sgn(sub(self.ref[i],self.ref[j]))))
            seen = set()
            while True:
                pos = {i:t for t,i in enumerate(self.order)}
                for j,y in enumerate(self.priority):
                    eligible = [x for x in self.priority[:j] if self.G[x][y]>0]
                    if eligible:
                        x = min(eligible,key=lambda i:(abs(pos[i]-pos[y]),i))
                        break
                else:
                    return self.finish()
                if self.sweep(x,y):
                    break
                if (x,y) in seen:
                    raise Stop('repeated pair')
                seen.add((x,y))

    def sgn(self,p):
        self.log['comparisons'] += 1
        return self.test(p)

    def shorter(self,i,j):
        t = self.sgn(sub(self.h[i],self.h[j]))
        if t:
            return (i,j) if t < 0 else (j,i)
        if i in self.frozen or j in self.frozen or self.G[i][j]!=1:
            raise Stop('forbidden tie')
        # Independent of slot position, also at the endpoint of a sweep.
        return tuple(sorted((i,j), reverse=self.reverse))

    def cross(self,i,j):
        x,y = self.shorter(i,j)
        a,b = self.h[x],self.h[y]
        c = self.G[x][y]
        t = self.sgn(sub(b,a,c))
        if c==2 and t<0:
            k = quotient(a, sub(b,a), self.sgn, self.limit+1)
            self.log['divisions'].append(k)
            p,q,r,s = 1+k,-k,-2-k,1+k
            u = sub(a,sub(b,a),k)
            v = sub(sub(b,a),u)
        else:
            s = -1 if t<0 else 1  # keep the raw zero, never negate it
            p,q,r = 1,0,-s*c
            u,v = a,ma.pscale(sub(b,a,c),s)
            self.log['unit_ties'] += int(not t and c==1)
            self.log['stationary'] += int(x in self.frozen)
        # Even on bad input, every restart charges a positive reference.
        fresh = []
        restart = False
        for label,prev,new in ((x,a,u),(y,b,v)):
            if label in self.frozen:
                if label!=x or q:
                    raise Stop('changed zero')
                continue
            val = self.sgn(new)
            if val<0 or self.sgn(sub(prev,new))<0:
                raise Stop('height')
            if val==0:
                fresh.append(label)
            if self.sgn(sub(self.ref[label],new,2))>=0:
                restart = True
        X = old.combine(p,self.X[x],q,self.X[y]) if q else self.X[x]
        Y = old.combine(r,self.X[x],s,self.X[y])
        if max(abs(t).bit_length() for t in X+Y)>self.limit:
            raise Stop('coordinate bound')
        self.commit(x,y,p,q,r,s,X,Y)
        self.h[x],self.h[y] = u,v
        self.frozen.update(fresh)
        self.log['zeros'].extend(fresh)
        return restart


def connected(B,log,detail,bits,anchor,reverse_ties):
    if ma.is_acyclic(B):
        log['stop']='acyclic'
        return True
    k = la.cochain(B)
    S = la.evaluate(B,k,1)
    kind,last = la.branch(S)
    if last is not None:
        log.update(stop='game',last=last)
        return la.extension(B,last,log)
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
    h = [ma.padd(a,ma.pscale(entry(idx,i),sigma)) for i,a in enumerate(A)]
    return OnWall(U,log,detail).run(h,sign,max(map(abs,ma.upper(B))),reverse_ties)


def decide(B,traces=None,*,bits=16,detail=False,anchor=0,reverse_ties=False):
    """Decide for skew integer B. Anchor is a slot modulo each component size."""
    ma.check_skew(B)
    if type(bits)!=int or bits<1 or type(anchor)!=int:
        raise ValueError('require positive integer bits and integer anchor')
    for part in ma.components(B):
        submatrix = [[B[i][j] for j in part] for i in part]
        log = {'vertices':part}
        if traces is not None:
            traces.append(log)
        try:
            if not connected(submatrix,log,detail,bits,anchor,reverse_ties):
                return False
        except Stop as err:
            log['stop'] = str(err)
            return False
    return True


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upper',action='store_true')
    parser.add_argument('--trace',action='store_true')
    parser.add_argument('--bits',type=int,default=16)
    parser.add_argument('--anchor',type=int,default=0)
    parser.add_argument('--reverse-ties',action='store_true')
    parser.add_argument('matrix')
    a=parser.parse_args()
    B=ma.from_upper([int(x) for x in a.matrix.split(',')]) if a.upper else json.loads(a.matrix)
    logs=[]
    print('YES' if decide(B,logs,detail=a.trace,bits=a.bits,anchor=a.anchor,reverse_ties=a.reverse_ties) else 'NO')
    if a.trace:
        def small(v):
            if isinstance(v,dict): return {k:small(x) for k,x in v.items()}
            if isinstance(v,(list,tuple)): return [small(x) for x in v]
            if isinstance(v,int) and v.bit_length()>2000: return hex(v)
            return v
        print(json.dumps(small(logs)))
