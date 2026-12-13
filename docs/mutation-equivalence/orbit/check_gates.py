"""Exact sanity checks for the all-mutable gate construction in GATES.md.

No LP or coverage claim. The small test list includes a repeated normal and
three Sanov generators. All comparisons use integers, including kernel tests.
"""
from math import gcd
from random import Random
from loop_return import loop_return, zero_at
from check_ice import extend, fire, h, mut, setup


def dot(x, y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def beta(x, y):
    a, b, c, d = x
    e, f, g, k = y
    return a*k-b*g-c*f+d*e


def s(j):
    # U^j V U^(-j) with both shears of size 4
    return 1+16*j, -64*j*j, 4, 1-16*j


def make():
    X = (-2, 1, -2, 1)
    normals = [(1, 0, 0, 1)]*2 + [s(j) for j in (1, 2, 3)]
    A = [[beta(y, z) for z in normals] for y in normals]
    P = setup(A)
    p = 1 << max(max(row) for row in P).bit_length()
    x = [beta(X, y) for y in normals]
    assert all(t % 4 == 3 for t in x)
    q = extend(P, [p*t for t in x])
    return q, p, list(h)*len(x)+[0]


def budget(row, x):
    return sum(t*u for t, u in zip(row, x) if t > 0)


def check(q, p, x):
    assert all(dot(row, x) == 0 for row in q)
    assert gcd(*q[-1]) == p and all(gcd(*row) < p for row in q[:-1])
    assert all(t % (2*p) == p for t in q[-1][:-1])


def run(seed=42):
    rng = Random(seed)
    q0, p, x0 = make()
    f = len(q0)-1
    loop = list(range(16))*2
    assert fire(q0, loop) == q0
    assert loop_return(q0, f, loop) == (0, q0)
    for invalid in ([0,0], [0,1,0,1], [f,f], [0], []):
        try:
            loop_return(q0, f, invalid)
        except ValueError:
            continue
        raise AssertionError('bad witness accepted')
    # A genuine loop missing the slice: any two mutations of different
    # vertices of the weight-2 directed triangle restore the matrix.
    triangle = [[0,2,-2],[-2,0,2],[2,-2,0]]
    assert loop_return(triangle, 0, [0,1]) is None
    assert all(budget(r, x0)>2*t for r,t in zip(q0,x0))
    check(q0, p, x0)
    # Zero at f is forced on the entire starting kernel: q P = 0, q != 0.
    assert all(dot(r[:-1], q0[f][:-1]) == 0 for r in q0[:-1])
    count = 0
    for sample in range(16):
        q = q0
        x = x0[:]
        # All choices between two occurrences of f are distinct here:
        # there is no f commutation, so no backtracking after exchanges.
        ks = [f]+rng.sample(range(f),1+sample%3)+[f]+rng.sample(range(f),1+sample%2)+[f]
        last = None
        for k in ks:
            t = budget(q[k],x)-x[k]
            assert t>x[k]
            x[k] = t
            q = mut(q,k)
            check(q,p,x)
            assert min(x)>0
            if k == f:
                assert budget(q[f],x) < 2*x[f]
                assert p*max(x[:-1]) <= 2*x[f]
                if last is not None:
                    assert (p*p-2)*last <= 2*x[f]
                last = x[f]
            else:
                assert budget(q[f],x) > 2*x[f]
            count += 1
        assert fire(q,ks[::-1]+loop+ks) == q
        if sample < 3:
            assert not zero_at(q,f)
            assert loop_return(q,f,ks[::-1]+loop+ks) == (len(ks),q0)
    print('p =',p,'; repeated-normal loop length =',len(loop))
    print(count,'fully mutable steps, 32 inter-gate estimates and 16 conjugated loops checked')


if __name__=='__main__':
    run()
