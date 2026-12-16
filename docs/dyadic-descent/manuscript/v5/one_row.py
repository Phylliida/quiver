"""One-row descent (v5). Python 3.10+, standard library. See README.md.

    python3 -I -B one_row.py --trace --upper 12,-10,2

The v4 module provides the tree exponents, polynomial extraction and source
games. The new code needs no interval or sign tests during the sweep.
"""
import argparse
import json
from math import isqrt
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here if (here/'laurent.py').exists() else here.parent/'v4'))
import laurent as l
ma = l.ma


def factors(U, root):
    """Compute A,F of section 7. All polynomials have ascending coefficients."""
    # U+tU^T = (tI-c)^T U^T. Thus K = -adj(tI-c)^T U.
    n = len(U)
    _, bs = ma.fl_adjugate(ma.coxeter(U))
    ms = [ma.mat_mul(ma.transpose(b), U) for b in reversed(bs)]
    def entry(i, j):
        return root.reduce(ma.ptrim([-m[i][j] for m in ms]))
    A = [entry(i, 0) for i in range(n)]
    sign = root.sign(A[0])
    if not sign:
        return None
    return A, [ma.pscale(entry(0, i), sign) for i in range(n)]


def scale_bits(n, beta):
    # Round R upwards to the next power of two, as permitted in the proof.
    return ((2*n*(1+beta))**(2*n*5*n*(n+3)*6*n)-1).bit_length()


def scaled_value(p, x, bits):
    """Return floor-Horner estimate of 2^bits p(x/2^bits)."""
    v = 0
    for c in reversed(p):
        v = (c << bits) + ((v*x) >> bits)
    return v


def bracket(root, bits):
    """Integers bounding 2^bits rho, width <= 4. Proposals are certified.

    The real root is isolated and simple in the interval provided. Local
    variables only: don't expand the precision of the backend's cache.
    """
    p, m = root.h, root.k
    L, H = root.L, root.H
    bits = max(bits, m)
    if root.d == 2:
        # The selected root is the larger root of a monic quadratic.
        r = isqrt((p[1]*p[1]-4*p[0]) << (2*bits))
        x = (r-(p[1] << bits)) // 2
        return x, x+1, bits
    def left(x, b):
        # Sign at x/2^b, calculated exactly with a positive denominator.
        v = p[-1]
        for i, c in enumerate(p[-2::-1], 1):
            v = v*x + (c << (b*i))
        assert v != 0  # no dyadic root > 1
        return (v < 0) == (root.sL < 0)
    dp = ma.pderiv(p)
    # Full polynomial evaluation of each proposed bracket, never trust
    # the fixed-point arithmetic alone. Otherwise use exact bisection.
    L <<= bits-m
    H <<= bits-m
    while H-L > 4:
        x = (L+H)//2
        acc = max(0, bits-(H-L).bit_length())
        if acc >= 16:
            k = min(bits, acc+acc//2)
            shift = bits-k
            y = x >> shift
            extra = 16+max(0, y.bit_length()-k)*len(p)
            u = scaled_value(p, y << extra, k+extra)
            v = scaled_value(dp, y << extra, k+extra)
            if v:
                y -= (u << k)//v
                lo, hi = y-2, y+2
                if (L <= lo << shift and hi << shift <= H and
                    ((hi-lo) << shift)*2 <= H-L and
                    left(lo, k) and not left(hi, k)):
                    L, H = lo << shift, hi << shift
                    continue
        # Cut unnecessary trailing zero bits before testing the midpoint.
        r = min(bits, (x & -x).bit_length()-1)
        if left(x >> r, bits-r):
            L = x
        else:
            H = x
    return L, H, bits


def rounded(A, F, root, b):
    """Round R^2(A+F)+RF, R=2^b, to within one in each coordinate."""
    target = [ma.padd(ma.pscale(ma.padd(u, v), 1 << (2*b)),
                      ma.pscale(v, 1 << b)) for u, v in zip(A, F)]
    size = max(abs(x).bit_length() for p in target for x in p)
    bits = size + (root.d+1)*(root.H.bit_length()-root.k+4) + 12
    while True:
        lo, hi, bits = bracket(root, bits)
        out = []
        for p in target:
            low = high = 0
            for c in reversed(p):
                low = (c << bits) + (low*(lo if low >= 0 else hi) >> bits)
                high = (c << bits) - (-high*(hi if high >= 0 else lo) >> bits)
            # Rounding the lower endpoint up is within 1 throughout.
            if high-low > 1 << bits:
                break
            out.append(-((-low) >> bits))
        else:
            return out
        bits *= 2


class Failed(Exception):
    pass


def descend(U, w, log):
    """Frozen priorities with restart on halving; log elementary operations.

    X has the current columns as rows, in persistent-label order.
    Return P,V with P^T U P=V in slot order, or raise Failed.
    """
    n = len(w)
    h = list(map(abs,w))
    if not all(h):
        raise Failed('zero height')
    X = [[(1 if w[i]>0 else -1)*int(i==j) for j in range(n)] for i in range(n)]
    slots = list(range(n))
    ref = h[:]
    completed = 0
    log.update(sweeps=0, restarts=0, steps=[])
    def change(x,y,p,q,r,s):
        a, b = h[x], h[y]
        u, v = X[x], X[y]
        h[x], h[y] = p*a+q*b, r*a+s*b
        X[x] = [p*i+q*j for i,j in zip(u,v)]
        X[y] = [r*i+s*j for i,j in zip(u,v)]
        if min(h[x],h[y]) <= 0 or h[x]>a or h[y]>b:
            raise Failed('height guard')
    def gram():
        return ma.mat_mul(ma.mat_mul(X, ma.sym(U)), ma.transpose(X))
    def shorter(i, j):
        x,y = sorted((i,j), key=h.__getitem__)
        a,b = h[x],h[y]
        if a == b or a*a+b*b <= G[x][y]*a*b:
            raise Failed('gap')
        return x,y
    G = gram()
    while True:
        priority = sorted(range(n),key=ref.__getitem__)
        for k,y in enumerate(priority):
            options = [x for x in priority[:k] if G[x][y]>0]
            if options:
                x = min(options,key=lambda v: abs(slots.index(v)-slots.index(y)))
                break
        else:
            P = ma.transpose([X[i] for i in slots])
            V = ma.mat_mul(ma.mat_mul(ma.transpose(P),U),P)
            if any(V[i][j] != int(i==j) if i>=j else V[i][j]>0
                   for i in range(n) for j in range(n)):
                raise Failed('bad endpoint')
            return P,V
        trav,other = shorter(x,y)
        i,j = slots.index(trav),slots.index(other)
        inc = 1 if i<j else -1
        log['sweeps'] += 1
        while i != j:
            u,v = slots[i],slots[i+inc]
            c = G[u][v]
            if c<0:
                raise Failed('route')
            slots[i],slots[i+inc] = v,u
            i += inc
            if not c:
                log['steps'].append(['swap',u,v])
                continue
            x,y = shorter(u,v)
            a,b = h[x],h[y]
            if c==2 and b<2*a:
                q=a//(b-a)
                change(x,y,q+1,-q,-q-2,q+1)
                log['steps'].append(['divide',x,y,q])
            else:
                sign = 1 if b>c*a else -1
                change(x,y,1,0,-sign*c,sign)
                log['steps'].append(['reflect',x,y,c,sign])
            G = gram()
            if 2*h[x]<=ref[x] or 2*h[y]<=ref[y]:
                log['restarts'] += 1
                ref = h[:]
                completed = 0
                break
        else:
            completed += 1
            if completed > n*(n-1)//2:
                raise Failed('epoch cap')


def connected(B,log):
    if ma.is_acyclic(B):
        log['stop']='acyclic'
        return True
    k=l.cochain(B)
    S=l.evaluate(B,k,1)
    kind,last=l.branch(S)
    if last is not None:
        log.update(stop='game',last=last)
        return l.extension(B,last,log)
    if kind=='excess-corank':
        log['stop']=kind
        return False
    data=l.polynomials(B,k)
    if data is None:
        log['stop']='determinant'
        return False
    f,column=data
    log['polynomial']=f
    root=ma.ExactOrder._spectral(f,dominance=False)
    if isinstance(root,str):
        log['stop']='real root'
        return False
    J=[root.sign(z) for z in column]
    log['kernel_signs']=J
    if 0 in J:
        log['stop']='zero kernel coordinate'
        return False
    n=len(B)
    edges=[(i,j) for i in range(n) for j in range(n)
           if i!=j and J[i]*S[i][j]*J[j]!=B[i][j]]
    order=ma.linear_extension(n,edges)
    if order is None:
        log['stop']='cyclic support'
        return False
    log['order']=order
    U=ma.companion(B,order)
    c=ma.coxeter(U)
    if ma.fl_adjugate(c)[0]!=f:
        log['stop']='inconsistent pencil'
        return False
    pair=factors(U,root)
    if pair is None:
        log['stop']='zero pivot'
        return False
    A,F=pair
    signs=[root.sign(p) for p in A]
    if (any(root.sign(ma.psub(ma.lin(col,A),[0]+a))
            for col,a in zip(ma.transpose(c),A)) or
        0 in signs or not (ma.st_ok(U,signs) or ma.st_ok(U,[-e for e in signs]))):
        log['stop']='sign test'
        return False
    b=scale_bits(len(B),max(map(abs,ma.upper(B))))
    w=rounded(A,F,root,b)
    log.update(scale_bits=b, max_bits=max(abs(x).bit_length() for x in w))
    try:
        P,V=descend(U,w,log)
    except Failed as exc:
        log['stop']=str(exc)
        return False
    log.update(P=P,V=V,stop='endpoint')
    return True


def decide(B,traces=None):
    ma.check_skew(B)
    for comp in ma.components(B):
        info={'vertices':comp}
        if traces is not None:
            traces.append(info)
        if not connected([[B[i][j] for j in comp] for i in comp],info):
            return False
    return True


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('--upper',action='store_true')
    p.add_argument('--trace',action='store_true')
    p.add_argument('input')
    args=p.parse_args()
    B=ma.from_upper(list(map(int,args.input.split(',')))) if args.upper else json.loads(args.input)
    logs=[]
    print('YES' if decide(B,logs) else 'NO')
    if args.trace:
        # Avoid decimal conversion limits, including on very large quotients.
        def safe(x):
            if isinstance(x,dict): return {k:safe(v) for k,v in x.items()}
            if isinstance(x,(list,tuple)): return [safe(v) for v in x]
            if isinstance(x,int) and x.bit_length()>2000: return hex(x)
            return x
        print(json.dumps(safe(logs)))
