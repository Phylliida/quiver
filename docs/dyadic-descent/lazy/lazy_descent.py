"""Lazy exact comparisons and resumable adaptive descent (Python 3.10+).

    python3 -I -B lazy_descent.py --upper --trace 12,-10,2
    python3 -I -B lazy_descent.py --method adaptive --bits 8 --upper --trace 4,-41,11

Computes the v5 factors using v4 Laurent helpers and the supplied MIT backend.
The input, local orders and optional certificates use zero-based indices.
"""
from functools import cmp_to_key
from itertools import zip_longest
from pathlib import Path
import argparse
import json
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here if (here/'laurent.py').is_file()
                       else here.parent/'manuscript'/'v4'))
import laurent as l

ma, dy = l.ma, l.dy


class Stop(Exception):
    """A necessary condition failed in the exact algorithm."""


def combine(p, a, q, b):
    return [p*x + q*y for x, y in zip(a, b)]


class Basis:
    """X[i] is a column indexed by label; order lists labels in slot order."""
    def __init__(self, U, log, detail):
        self.U = U
        self.n = len(U)
        self.X = ma.identity(self.n)
        self.order = list(range(self.n))
        self.G = ma.sym(U)
        self.log, self.detail = log, detail
        log.update(strict=0, swaps=0, sweeps=0, halvings=0)
        if detail:
            log['steps'] = []

    def orient(self, signs):
        for i, sign in enumerate(signs):
            if sign < 0:
                self.X[i] = [-x for x in self.X[i]]
                for j in range(self.n):
                    if i != j:
                        self.G[i][j] = self.G[j][i] = -self.G[i][j]
                if self.detail:
                    self.log['steps'].append(('negate', i))

    def commit(self, x, y, p, q, r, s, X, Y):
        """Two columns and the symmetric Gram matrix. No tests after commit."""
        G = self.G
        c = G[x][y]
        for z in range(self.n):
            if z != x and z != y:
                a, b = G[x][z], G[y][z]
                G[x][z] = G[z][x] = p*a + q*b
                G[y][z] = G[z][y] = r*a + s*b
        G[x][y] = G[y][x] = 2*(p*r+q*s)+c*(p*s+q*r)
        self.X[x], self.X[y] = X, Y
        self.log['strict'] += 1
        if self.detail:
            self.log['steps'].append(('cross', x, y, p, q, r, s))

    def sweep(self, i, j):
        """An interrupted strict crossing leaves even the slot order untouched."""
        traveller, end = self.shorter(i, j)
        slots = self.order
        start, goal = slots.index(traveller), slots.index(end)
        step = 1 if start < goal else -1
        self.log['sweeps'] += 1
        for a in range(start, goal, step):
            b = a + step
            other = slots[b]
            c = self.G[traveller][other]
            if c < 0:
                raise Stop('route')
            if c:
                halved = self.cross(traveller, other)
            else:
                halved = False
                self.log['swaps'] += 1
                if self.detail:
                    self.log['steps'].append(('swap', traveller, other))
            slots[a], slots[b] = slots[b], slots[a]
            if halved:
                self.log['halvings'] += 1
                return True
        return False

    def finish(self):
        P = ma.transpose([self.X[i] for i in self.order])
        V = ma.mat_mul(ma.transpose(P), ma.mat_mul(self.U, P))
        if (any(V[i][j] != int(i == j) if i >= j else V[i][j] > 0
                for i in range(self.n) for j in range(self.n))
                or not ma.is_connected(ma.sym(V))):
            raise Stop('endpoint')
        if self.detail:
            self.log.update(P=P, V=V)
        self.log['stop'] = 'endpoint'
        return True


class ToLimit(Exception):
    """Stop intermediate stages early, keeping the last committed basis."""


class Adaptive(Basis, dy._Frame):
    """Reuse v3's shorter/next_pair/reduce. Reweight the live basis in place."""
    def reweight(self, row, exact, cap):
        self.exact, self.cap = exact, cap
        vals = [sum(x*y for x, y in zip(row, col)) for col in self.X]
        err = [0 if exact else sum(map(abs, col)) for col in self.X]
        if any(abs(value) <= e for value, e in zip(vals, err)):
            raise dy._MorePrecision
        self.orient(vals)
        self.h, self.err = list(map(abs, vals)), err

    def cross(self, i, j):
        x, y = self.shorter(i, j)
        a, b = self.h[x], self.h[y]
        c = self.G[x][y]
        if c == 2 and b < 2*a:
            k = a // (b-a)
            p, q, r, s = k+1, -k, -k-2, k+1
        else:
            s = 1 if b > c*a else -1
            p, q, r = 1, 0, -s*c
        u, v = self.X[x], self.X[y]
        X = combine(p, u, q, v) if q else u
        Y = combine(r, u, s, v)
        e, f = (0, 0) if self.exact else (sum(map(abs, X)), sum(map(abs, Y)))
        if max(e, f).bit_length() > self.cap:
            raise ToLimit
        hx, hy = p*a+q*b, r*a+s*b
        if hx <= e or hy <= f:
            raise dy._MorePrecision
        self.commit(x, y, p, q, r, s, X, Y)
        self.h[x], self.h[y] = hx, hy
        self.err[x], self.err[y] = e, f
        return hx.bit_length() < a.bit_length() or hy.bit_length() < b.bit_length()


def adaptive_run(o, beta, bits, log, detail):
    n = o.n
    exponent = (2*n**6 + 6*n**5 + 30*n**4 + 15*n**3 + 3)//4
    limit = (2*n).bit_length() + exponent*(n*(1+beta)).bit_length()
    bits = min(bits, limit)
    state = Adaptive(o.U, log, detail)
    log['stages'] = []
    while True:
        stage = {'bits':bits, 'kept':log['strict']}
        log['stages'].append(stage)
        try:
            state.reweight(dy._heights(o, bits), bits == limit, limit)
            # reduce() resets only the current epoch's completion ledger.
            state.reduce()
            return state.finish()
        except ToLimit:
            stage['basis_guard'] = True
            bits = limit
        except dy._MorePrecision:
            if bits == limit:
                raise Stop('final height')
            bits = min(2*bits, limit)
        except dy._Obstruction:
            raise Stop('obstruction') from None
        finally:
            stage['new'] = log['strict'] - stage['kept']


# Laurent mode. Each column carries two polynomials evaluated at the
# same isolated real root. A tuple (p,q) stands for p(rho) + eps*q(rho),
# ordered for infinitesimal positive eps. Nothing is rounded irreversibly.
def linear(a, u, b, v):
    return ([a*x+b*y for x,y in zip_longest(u[0],v[0],fillvalue=0)],
            [a*x+b*y for x,y in zip_longest(u[1],v[1],fillvalue=0)])


class Signs:
    def __init__(self, root, bits, log):
        from copy import copy
        self.root = copy(root)  # do not enlarge the shared spectral cache
        self.log = log
        self.zeros = set()
        log.update(refinements=[], zero_tests=0, comparisons=0)
        self.refine(bits)
        log['initial_bits'] = self.bits

    def refine(self, bits):
        R = self.root
        R.refine_to(bits)
        self.bits = R.k - (R.H-R.L-1).bit_length()
        self.log['final_bits'] = self.bits
        # Uniform denominator 2^(k*(degree-1)). rho is positive.
        self.bounds = [(R.L**i << (R.k*(R.d-1-i)),
                        R.H**i << (R.k*(R.d-1-i))) for i in range(R.d)]

    def value(self, p):
        if not any(p):
            return 0
        if len(p)>self.root.d:
            raise ArithmeticError('unreduced polynomial')
        tested = False
        while True:
            lo = hi = 0
            for a,(left,right) in zip(p,self.bounds):
                lo += a*(left if a >= 0 else right)
                hi += a*(right if a >= 0 else left)
            if lo>0: return 1
            if hi<0: return -1
            if not tested:
                key = tuple(p)
                if key in self.zeros:
                    return 0
                self.log['zero_tests'] += 1
                if self.root.is_zero(p):
                    self.zeros.add(key)
                    return 0
                tested = True
            # Only this pending comparison is retried.
            old = self.bits
            self.refine(2*old)
            self.log['refinements'].append((self.log.get('strict', 0), old, self.bits))

    def __call__(self, h):
        self.log['comparisons'] += 1
        return self.value(h[0]) or self.value(h[1])

    def cmp(self, u, v):
        self.log['comparisons'] += 1
        s = self.value([x-y for x,y in zip_longest(u[0],v[0],fillvalue=0)])
        return s or self.value([x-y for x,y in zip_longest(u[1],v[1],fillvalue=0)])


def quotient(a, d, sign, cap):
    """Find the unique k >= 1 with 0 < a-k*d < d in right-limit order."""
    if not sign.value(d[0]) and sign.value(a[0]):
        raise Stop('unbounded quotient')
    def test(k):
        s = sign(linear(1,a,-k,d))
        if not s:
            raise Stop('zero remainder')
        return s
    lo, hi = 1, 2  # known a>d>0
    while test(hi)>0:
        if hi.bit_length()>cap:
            raise Stop('quotient cap')
        lo, hi = hi, 2*hi
    while hi-lo>1:
        m=(lo+hi)//2
        if test(m)>0: lo=m
        else: hi=m
    return lo


class Laurent(Basis):
    def start(self, signs, A, F, beta):
        n = self.n
        # Upper bound on log2(T) from section 7. Only its bit count is needed.
        logT = 10*n*n*(n+3)*(2*n*(1+beta)).bit_length()
        self.cap = 16*n*logT
        self.sign = signs
        self.h = [(ma.padd(a,f),f) for a,f in zip(A,F)]
        signs = list(map(self.sign,self.h))
        if 0 in signs:
            raise Stop('zero height')
        self.orient(signs)
        self.h = [(ma.pscale(a,s),ma.pscale(b,s)) for (a,b),s in zip(self.h,signs)]

    def shorter(self, i, j):
        cmp = self.sign.cmp(self.h[i],self.h[j])
        if not cmp:
            raise Stop('tie')
        return (i,j) if cmp<0 else (j,i)

    def cross(self, i, j):
        x,y = self.shorter(i,j)
        a,b = self.h[x],self.h[y]
        c = self.G[x][y]
        if c.bit_length()>self.cap:
            raise Stop('contact cap')
        diff = self.sign(linear(1,b,-c,a))
        if not diff:
            raise Stop('zero reflection')
        if c==2 and diff<0:
            k = quotient(a, linear(1,b,-1,a), self.sign, self.cap)
            p,q,r,s = k+1,-k,-k-2,k+1
        else:
            p,q,r,s = 1,0,-diff*c,diff
        hx = linear(p,a,q,b) if q else a
        hy = linear(r,a,s,b)
        # Only the linear consequences of the gap are needed.
        if self.sign(hx)<=0 or self.sign(hy)<=0:
            raise Stop('nonpositive')
        halved = (self.sign(linear(2,hx,-1,self.ref[x]))<=0 or
                  self.sign(linear(2,hy,-1,self.ref[y]))<=0)
        if diff<0 and self.sign(linear(2,hy,-1,b))>=0:
            raise Stop('flip guard')
        u,v = self.X[x],self.X[y]
        X = combine(p,u,q,v) if q else u
        Y = combine(r,u,s,v)
        self.commit(x,y,p,q,r,s,X,Y)
        self.h[x],self.h[y] = hx,hy
        return halved

    def run(self):
        n = self.n
        while True:
            if self.log['halvings']>n*(4*self.cap+1):
                raise Stop('epoch cap')
            self.ref = self.h[:]
            priority = sorted(range(n),key=cmp_to_key(
                lambda i,j: self.sign.cmp(self.ref[i],self.ref[j])))
            seen = set()
            while True:
                pos = {v:i for i,v in enumerate(self.order)}
                for j,y in enumerate(priority):
                    options = [x for x in priority[:j] if self.G[x][y]>0]
                    if options:
                        x = min(options,key=lambda v:abs(pos[v]-pos[y]))
                        break
                else:
                    return self.finish()
                if self.sweep(x,y):
                    break
                if (x,y) in seen:
                    raise Stop('repeated pair')
                seen.add((x,y))


def connected(B, method, bits, log, detail):
    if ma.is_acyclic(B):
        log['stop'] = 'acyclic'
        return True
    beta = max(map(abs,ma.upper(B)))
    if method=='adaptive':
        if dy._extension_succeeds(B):
            log['stop'] = 'game'
            return True
        o=dy._select(B)
        if o is None:
            raise Stop('selection')
        log['order'] = o.order
        return adaptive_run(o,beta,bits,log,detail)
    k=l.cochain(B)
    S=l.evaluate(B,k,1)
    kind,last=l.branch(S)
    if last is not None:
        log.update(stop='game',last=last)
        return l.extension(B,last,log)
    if kind=='excess-corank':
        raise Stop(kind)
    data = l.polynomials(B,k)
    if data is None:
        raise Stop('determinant')
    f, col = data
    log['polynomial'] = f
    root = ma.ExactOrder._spectral(f,dominance=False)
    if isinstance(root,str):
        raise Stop('real root')
    signs = Signs(root,bits,log)
    J = [signs.value(root.reduce(p)) for p in col]
    if 0 in J:
        raise Stop('zero kernel coordinate')
    n = len(B)
    edges = [(i,j) for i in range(n) for j in range(n)
             if i!=j and J[i]*S[i][j]*J[j]!=B[i][j]]
    order = ma.linear_extension(n,edges)
    if order is None:
        raise Stop('cyclic support')
    log.update(kernel_signs=J, order=order)
    U = ma.companion(B,order)
    actual,coeffs = ma.fl_adjugate(ma.coxeter(U))
    if actual!=f:
        raise Stop('inconsistent pencil')
    # K(t) = -adj(tI-c)^T U. Since U e_0=e_0, A is the negative
    # first row of adj(tI-c), a left eigenrow if nonzero at rho.
    coeffs.reverse()
    A = [root.reduce([-C[0][j] for C in coeffs]) for j in range(n)]
    sg = [signs.value(a) for a in A]
    if 0 in sg or not (ma.st_ok(U,sg) or ma.st_ok(U,[-s for s in sg])):
        raise Stop('sign test')
    F = [root.reduce([-sg[0]*sum(C[i][0]*U[i][j] for i in range(j+1))
                      for C in coeffs]) for j in range(n)]
    state = Laurent(U,log,detail)
    state.start(signs,A,F,beta)
    return state.run()


def decide(B, traces=None, *, method='laurent', bits=None, detail=False):
    """Boolean decision; optional traces list. Inputs are never mutated.

    laurent: bits controls starting width of the root interval, not heights.
    adaptive: bits is the starting scale exponent of v3 integer weights.
    """
    ma.check_skew(B)
    if method not in ('laurent','adaptive'):
        raise ValueError('expected laurent or adaptive')
    if bits is None:
        bits=16 if method=='laurent' else 64
    if type(bits) is not int or bits<1:
        raise ValueError('bits must be a positive integer')
    for comp in ma.components(B):
        log={'vertices':comp}
        if traces is not None:
            traces.append(log)
        try:
            if not connected([[B[i][j] for j in comp] for i in comp],
                             method,bits,log,detail):
                return False
        except Stop as exc:
            log['stop']=str(exc)
            return False
    return True


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__.splitlines()[0])
    cli.add_argument('--upper',action='store_true')
    cli.add_argument('--trace',action='store_true')
    cli.add_argument('--method',choices=('laurent','adaptive'),default='laurent')
    cli.add_argument('--bits',type=int)
    cli.add_argument('matrix')
    args=cli.parse_args()
    B=ma.from_upper(list(map(int,args.matrix.split(',')))) if args.upper else json.loads(args.matrix)
    logs=[]
    print('YES' if decide(B,logs,method=args.method,bits=args.bits,detail=args.trace) else 'NO')
    if args.trace:
        def safe(x):
            if isinstance(x,dict): return {k:safe(v) for k,v in x.items()}
            if isinstance(x,(list,tuple)): return [safe(v) for v in x]
            if isinstance(x,int) and x.bit_length()>2000: return hex(x)
            return x
        print(json.dumps(safe(logs)))
