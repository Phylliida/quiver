"""Exact examples and a reference implementation of the two rational trials.

Run with: python3 -B -I check_v3.py [path/to/src-zip]
The two unmodified Python modules supplied with the original dyadic note
are needed. This is a paper companion, not the production decision routine.
"""
from itertools import product
from pathlib import Path
from random import Random
import sys

if not __debug__:
    raise SystemExit('Assertions must be enabled for these checks.')
HERE = Path(__file__).resolve().parent
SRC = HERE / 'supplied'  # in the source archive
if not SRC.is_dir():
    SRC = HERE / '../../src-zip'  # in the research checkout
if __name__ == '__main__' and len(sys.argv) > 1:
    SRC = Path(sys.argv[1])
if not (SRC / 'mutation_acyclic_dyadic.py').is_file():
    raise SystemExit('Supply the directory containing mutation_acyclic_dyadic.py and mutation_acyclic.py.')
sys.path.insert(0, str(SRC.resolve()))
import mutation_acyclic_dyadic as d
ma = d.ma


def trial_data(n, beta):
    """Return bit count, common denominator and two numerators in Appendix C."""
    D = n*(1+beta)
    denominator = 8 * D**(n*n*(n+5)//2+n)
    bits = (2*n).bit_length() + ((3*n**3 + 48*n*n + 1)//2)*D.bit_length()
    center = 3*denominator//2
    return bits, denominator, (center-1, center+1)


def rational_row(order, numerator, denominator, bits):
    """Enclose and round the common-denominator multiple of the mixed row."""
    rho = order.R
    def first_abs(row):
        a = next(p for p in row if rho.sign(p))
        return ma.pscale(a, rho.sign(a))
    a, b = first_abs(order.lp), first_abs(order.lm)
    pp = ma.pscale(b, numerator)
    mm = ma.pscale(a, denominator)
    polys = [rho.reduce(ma.padd(ma.pmul(pp,x),ma.pmul(mm,y)))
             for x,y in zip(order.lp,order.lm)]
    work = bits+8
    scale = 1 << bits
    while True:
        rho.refine_to(work)
        bounds = [rho.bounds(p) for p in polys]
        size = max(max(-l, h) for l,h in bounds)
        if size and all(4*scale*(h-l) <= size for l,h in bounds):
            return [round(scale*l/size) for l,h in bounds]
        work *= 2


def outcomes(order, beta):
    """Try both choices, even if the first succeeds, for comparison."""
    bits, den, nums = trial_data(order.n, beta)
    for num in nums:
        w = rational_row(order, num, den, bits)
        assert max(map(abs,w)) <= (1 << bits)
        V = d.dyadic_descent(order.U, w)  # zero allowance
        yield V is not None and ma.is_connected(ma.sym(V))


def two_trial_decide(B):
    ma.check_skew(B)
    for comp in ma.components(B):
        b = [[B[i][j] for j in comp] for i in comp]
        if ma.is_acyclic(b) or d._extension_succeeds(b):
            continue
        order = d._select(b)
        if order is None or not any(outcomes(order, max(map(abs,sum(b,[]))))):
            return False
    return True


def trace_check():
    B = ma.from_upper([0,3,-1,1,0,3])
    o = d._select(B)
    assert o.order == (0,1,2,3)
    V = [[1,0,0,-1],[0,1,-1,-3],[0,0,1,0],[0,0,0,1]]
    P = [[1,0,0,0],[0,0,1,0],[0,-1,1,3],[0,-3,3,8]]
    assert ma.mat_mul(ma.transpose(P),ma.mat_mul(o.U,P)) == V
    for value in (11,10):
        assert ma.mat_mul([[1,5,3*value-1,-value]],P) == [[1,1,4,value-3]]
        f = d._Frame(o.U, [1,5,3*value-1,-value], 0)
        assert f.next_pair() == (3,2) and f.sweep(3,2)
        assert f.order == [0,1,3,2] and f.h == [1,5,1,value]
        assert f.G[2] == [0,1,2,3] and f.next_pair() == (2,1)
        assert f.sweep(2,1) == (value == 10)
        if value == 10:
            assert f.order == [0,1,2,3] and f.h == [1,5,1,7]
            assert f.next_pair() == (2,1) and not f.sweep(2,1)
        assert f.h == [1,4,1,value-3] and f.order == [0,2,1,3]
        assert f.next_pair() is None and f.reduce() == V
    f = d._Frame(o.U, d._heights(o,64), 1)
    assert f.sweep(*f.next_pair()) and not f.sweep(*f.next_pair()) and f.next_pair() is None
    assert f.reduce() == V
    print('Four vertices: both hand traces and the 64-bit run passed.')


def triangle():
    B = ma.from_upper([12,-10,2])
    o = d._select(B)
    assert o.order == (0,1,2)
    init = ma.ExactOrder(B,ma.winding_order(B),dominance=False)
    assert init.order == (1,2,0)
    assert ma.perron_vectors(init)[0] == [[-8,36],[0,-92],[-2,-106]]
    P = [[1,0,0],[0,-5,6],[0,-6,7]]
    V = [[1,0,-2],[0,1,-2],[0,0,1]]
    assert ma.mat_mul(ma.transpose(P),ma.mat_mul(o.U,P)) == V
    assert o.R.h == [1,-6,1]
    assert o.lp == [[0,4],[-12,16],[10,-14]]
    assert o.lm == [[0,-4],[-12,56],[10,-46]]
    # Verify both coefficients of the affine height plot, before normalization.
    assert [ma.lin(col,o.lp) for col in ma.transpose(P)] == [[0,4],[0,4],[-2,-2]]
    assert [ma.lin(col,o.lm) for col in ma.transpose(P)] == [[0,-4],[0,-4],[-2,14]]
    check_products(o,P,V)
    for bits, expected in [(10,[11,1024,-855]),(11,[22,2048,-1710]),
                           (64,[197972471728153641,18446744073709551616,-15405282140045985287])]:
        assert d._heights(o,bits) == expected
        f = d._Frame(o.U,expected,1)
        try:
            v = f.reduce()
        except d._MorePrecision:
            assert bits == 10
        else:
            assert bits != 10 and v == V
        assert f.err == [1,13,11]
        if bits < 64:
            assert f.h == [i*(1 << (bits-10)) for i in [11,159,10]]
    print('Triangle: orientation correction, graph coefficients, 10/11/64-bit traces passed.')


def check_products(order,P,E):
    """Lemma 9.6 for the triangle, using integer polynomial arithmetic modulo rho^2-6rho+1."""
    R = order.R
    def times(x,y):
        return R.reduce(ma.pmul(x,y))
    def dot(xs,ys):
        val = []
        for x,y in zip(xs,ys):
            val = ma.padd(val,times(x,y))
        return R.reduce(val)
    def mm(A,B):
        return [[dot(row,col) for col in ma.transpose(B)] for row in A]
    def constant(A):
        return [[[x] if x else [] for x in row] for row in A]
    def signed_minor(A,i,j):
        k,l = [v for v in range(3) if v != i]
        m,n = [v for v in range(3) if v != j]
        det = ma.psub(times(A[k][m],A[l][n]), times(A[k][n],A[l][m]))
        return ma.pscale(det,(-1)**(i+j))
    pencil = [[[E[j][i],E[i][j]] for j in range(3)] for i in range(3)]
    adj = [[signed_minor(pencil,j,i) for j in range(3)] for i in range(3)]
    Z = ma.transpose(mm(mm(constant(ma.transpose(E)),adj),constant(E)))
    a,b = [[times([0,4],x) for x in row] for row in (order.lp,order.lm)]
    X,Y = mm([a,b],constant(P))
    C = dot(mm([b],constant(ma.inv_unitri(order.U)))[0],a)
    deriv = R.reduce(ma.pderiv(order.f))
    for i,j in product(range(3), repeat=2):
        lhs = times(deriv,times(X[i],Y[j]))
        assert lhs and lhs == times(C,Z[i][j])
    print('Mixed-product identity: all nine entries for the triangle passed.')


def check_ratios():
    # Compare the two absolute-coefficient rows to the square of the product drop.
    counts = [0,0,0]
    for a in range(1,90):
        for b in range(a+1,116):
            for c in range(1,1+(a*a+b*b-1)//(a*b)):
                if c==2 and b<2*a:
                    k=a//(b-a)
                    rows=[(k+1,-k),(-k-2,k+1)]
                    op=2
                else:
                    op=int(c*a>b)
                    rows=[(1,0),(-c,1)]  # absolute values ignore final sign
                h=[abs(i*a+j*b) for i,j in rows]
                if min(h)==0:
                    continue
                for x,(i,j) in zip(h,rows):
                    assert (abs(i)*a+abs(j)*b)*(h[0]*h[1])**2 <= x*(a*b)**2
                counts[op]+=1
    print('Local product-drop inequalities (ordinary, flip, division):',counts)


def compare():
    for upper in ([12,-10,2], [0,3,-1,1,0,3], [1,2,-2,0,-2,2], [2,-2,2], [0,1,1,1,-1,1]):
        B=ma.from_upper(upper)
        assert two_trial_decide(B) == d.decide(B)
    neg = d._select(ma.from_upper([1,2,-2,0,-2,2]))
    assert neg is not None and list(outcomes(neg,2)) == [False,False]
    print('Rank-four sign pass: both rational trials rejected.')
    # Use one cyclic orientation per ordered triple. Do not count triage as a height trial.
    counts={}
    for a,b,c in product(range(1,6), repeat=3):
        B=ma.from_upper([a,-b,c])
        result=d.decide(B)
        if d._extension_succeeds(B):
            got=True
            tag='extension'
        elif (o:=d._select(B)) is None:
            got=False
            tag='selection failure'
        else:
            tag=tuple(outcomes(o,max(a,b,c)))
            got=any(tag)
        counts[tag]=counts.get(tag,0)+1
        assert got==result, (a,b,c,tag)
    print('Two-trial agreement, 125 directed triangles (multiplicities 1..5):',counts)
    rng=Random(734)
    checked=0
    for _ in range(36):
        n=4
        B=ma.from_upper([rng.randrange(4) for _ in range(n*(n-1)//2)])
        for _ in range(4):
            B=ma.mutate(B,rng.randrange(n))
        if ma.is_acyclic(B) or not ma.is_connected(B) or d._extension_succeeds(B):
            continue
        assert max(map(abs,sum(B,[])))<2**30
        order=d._select(B)
        assert order is not None and any(list(outcomes(order,max(map(abs,sum(B,[]))))))
        checked+=1
    print('Mutated rank-four positives reaching the two trials:',checked)


if __name__=='__main__':
    trace_check()
    triangle()
    check_ratios()
    compare()
