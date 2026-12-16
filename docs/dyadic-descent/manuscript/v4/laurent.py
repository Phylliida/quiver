"""Exact reference implementation for the v4 draft (Python 3, standard library).

    python3 -B -I laurent.py --upper 12,-10,2
    python3 -B -I laurent.py --trace '[[0,2,-2],[-2,0,2],[2,-2,0]]'

All vertex numbers in the API are zero-based. The two supplied files provide
arithmetic at an isolated real root, the source game, and dyadic descent.
Neither the old order selector nor the loop over final vertices is used.
"""
import argparse
from collections import deque
from fractions import Fraction
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
SUPPLIED = HERE / 'supplied'
if not SUPPLIED.is_dir():
    SUPPLIED = HERE.parent.parent / 'src-zip'
sys.path.insert(0, str(SUPPLIED.resolve()))
import mutation_acyclic_dyadic as dy
ma = dy.ma


def winding_sum(B, cycle):
    """Split both ways, using the inherited traversal on both pieces."""
    pending = [cycle]
    total = 0
    while pending:
        c = pending.pop()
        m = len(c)
        chord = next(((i, j) for i in range(m) for j in range(i+2, m)
                      if (i or j < m-1) and B[c[i]][c[j]]), None)
        if chord is None:
            steps = [B[v][c[(i+1) % m]] for i, v in enumerate(c)]
            total += int(min(steps) > 0) - int(max(steps) < 0)
        else:
            i, j = chord
            pending.extend([c[i:j+1], c[j:] + c[:i+1]])
    return total


def cochain(B, root=0):
    """Arrow exponents in the tree normalization. B is connected."""
    paths = {root: [root]}
    queue = deque([root])
    while queue:
        u = queue.popleft()
        for v, b in enumerate(B[u]):
            if b and v not in paths:
                paths[v] = paths[u]+[v]
                queue.append(v)
    if len(paths) != len(B):
        raise ValueError('cochain requires a connected input')
    k = {}
    for i, row in enumerate(B):
        for j, b in enumerate(row):
            if b > 0:
                a, c = paths[i], paths[j]
                m = max(r for r, (u, v) in enumerate(zip(a, c)) if u == v)
                # Common ancestor -> i -> j -> common ancestor; two vertices
                # means a tree edge. The nontree arrow must be traversed i -> j.
                cycle = a[m:] + c[m+1:][::-1]
                k[i,j] = winding_sum(B,cycle) if len(cycle)>2 else 0
    return k


def evaluate(B, k, t, shift=0):
    """t**shift M(t); use t=+-1, or shift sufficient to clear Laurent powers."""
    n = len(B)
    M = ma.identity(n)
    def power(a):
        if t in (1,-1):
            return t if a % 2 else 1
        if a < 0:
            raise ValueError('insufficient power to clear denominators')
        return t**a
    for i in range(n):
        M[i][i] = (1+t)*power(shift)
    for (i,j), e in k.items():
        c = B[i][j] if e % 2 else -B[i][j]
        M[i][j] = c*power(shift+e)
        M[j][i] = c*power(shift+1-e)
    return M


def branch(S):
    """Return (kind, last vertex or None). Positive pivots by label order."""
    A = [list(map(Fraction, row)) for row in S]
    remaining = list(range(len(A)))
    while remaining:
        if any(A[i][i]<0 for i in remaining):
            return 'indefinite', None
        p = next((i for i in remaining if A[i][i]), None)
        if p is None:
            if any(A[i][j] for i in remaining for j in remaining):
                return 'indefinite', None
            if len(remaining)==1:
                return 'corank-one', remaining[0]
            return 'excess-corank', None
        remaining.remove(p)
        for i in remaining:
            for j in remaining:
                A[i][j] -= A[i][p]*A[p][j]/A[p][p]
    return 'definite', 0


def extension(B, last, trace):
    if not dy._small(B):
        return False
    others = [i for i in range(len(B)) if i != last]
    for k, v in enumerate(others):
        B, block = dy._game(B, others[:k], v)
        if B is None or block is not None:
            return False
    B, pivot = dy._game(B, others, last)
    if B is None:
        return False
    if pivot is not None:
        trace['pivot'] = pivot
        B, block = dy._game(B, [i for i in range(len(B)) if i != pivot], pivot)
        if B is None or block is not None:
            return False
    return ma.is_acyclic(B)


def divexact(x, y):
    q, r = divmod(x, y)
    if r:
        raise ArithmeticError('nonintegral elimination step')
    return q


def det_column(A):
    """Bareiss elimination of [A|e_0], then solve for adj(A)e_0.

    Return None if singular. Each update gives an integer bordered minor.
    """
    n = len(A)
    rows = [row+[int(i==0)] for i,row in enumerate(A)]
    prev = sign = 1
    for i in range(n):
        p = next((j for j in range(i,n) if rows[j][i]), None)
        if p is None:
            return None
        if i != p:
            rows[i], rows[p] = rows[p], rows[i]
            sign = -sign
        pivot = rows[i][i]
        for j in range(i+1,n):
            f = rows[j][i]
            for r in range(i+1,n+1):
                rows[j][r] = divexact(pivot*rows[j][r]-f*rows[i][r],prev)
            rows[j][i] = 0
        prev = pivot
    det = sign*prev
    z = [0]*n
    for i in reversed(range(n)):
        rhs = det*rows[i][n] - sum(rows[i][j]*z[j] for j in range(i+1,n))
        z[i] = divexact(rhs,rows[i][i])
    return det, z


def unpack(value, radix):
    """Signed least significant digit first, unique for |digit| < radix/2."""
    digits = []
    while value:
        r = value % radix
        if r >= radix//2:
            r -= radix
        digits.append(r)
        value = (value-r)//radix
    return digits


def polynomials(B, k):
    """Compute det M(t) and a positively scaled adjugate column. None on failure."""
    n = len(B)
    beta = max(abs(b) for row in B for b in row)
    radix = 1 << (2+n*(2*n*(1+beta)).bit_length())
    # Smallest uniform shift making every exponent nonnegative.
    shift = max([0]+[-e for e in k.values()]+[e-1 for e in k.values()])
    data = det_column(evaluate(B,k,radix,shift))
    if not data:
        return None
    raw, z = data
    f = unpack(raw,radix)
    d = shift*n
    if any(f[:d]) or len(f) != d+n+1 or f[d] != 1 or f[-1] != 1:
        return None
    return f[d:], [unpack(x,radix) for x in z]


def select(B, k, S, trace):
    data = polynomials(B,k)
    if not data:
        trace['stop'] = 'determinant'
        return None
    f, col = data
    trace['polynomial'] = f
    R = ma.ExactOrder._spectral(f,dominance=False)
    if isinstance(R,str):
        trace['stop'] = 'real root'
        return None
    signs = [R.sign(p) for p in col]
    trace['kernel_signs'] = signs
    if 0 in signs:
        trace['stop'] = 'zero cofactor'
        return None
    n = len(B)
    U = [[(signs[i]*signs[j]*S[i][j]-B[i][j])//2
          for j in range(n)] for i in range(n)]
    edges = [(i,j) for i in range(n) for j in range(n) if i!=j and U[i][j]]
    order = ma.linear_extension(n,edges)
    if order is None:
        trace['stop'] = 'cyclic support'
        return None
    trace['order'] = order
    # Reconstruct from B, independently of assumptions on the cycle sums.
    candidate = ma.ExactOrder(B,order,dominance=False)
    if candidate.f!=f or candidate.type!='wild' or not ma.sign_test(candidate,candidate.lp):
        trace['stop'] = 'spectral or sign check'
        return None
    return candidate


def connected(B, trace, root=0):
    if ma.is_acyclic(B):
        trace['stop'] = 'acyclic'
        return True
    k = cochain(B,root)
    S = evaluate(B,k,1)
    kind, last = branch(S)
    trace['form'] = kind
    if last is not None:
        trace.update(last=last,stop='extension')
        return extension(B,last,trace)
    if kind == 'excess-corank':
        trace['stop'] = 'excess-corank'
        return False
    order = select(B,k,S,trace)
    if order is None:
        return False
    n = len(B)
    beta = max(abs(b) for row in B for b in row)
    exponent = (2*n**6 + 6*n**5 + 30*n**4 + 15*n**3 + 3)//4
    limit = (2*n).bit_length()+exponent*(n*(1+beta)).bit_length()
    bits = min(64,limit)
    while True:
        trace['bits'] = bits
        w = dy._heights(order,bits)
        try:
            frame = dy._Frame(order.U,w,int(bits<limit))
            V = frame.reduce()
            trace['stop'] = 'endpoint'
            return ma.is_connected(ma.sym(V))
        except dy._Obstruction:
            trace['stop'] = 'obstruction'
            return False
        except dy._MorePrecision:
            if bits==limit:
                trace['stop'] = 'precision limit'
                return False
            bits = min(2*bits,limit)


def decide(B, traces=None):
    """Polynomial decision algorithm. Optionally append one dict per tested component."""
    ma.check_skew(B)
    for comp in ma.components(B):
        trace = {'vertices':comp}
        if traces is not None:
            traces.append(trace)
        if not connected([[B[i][j] for j in comp] for i in comp],trace):
            return False
    return True


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--upper',action='store_true',help='comma-separated strict upper triangle')
    parser.add_argument('--trace',action='store_true',help='report zero-based choices, polynomials in ascending degree')
    parser.add_argument('matrix',help='JSON matrix, or upper triangle with --upper')
    args = parser.parse_args()
    try:
        B = ma.from_upper([int(x) for x in args.matrix.split(',')]) if args.upper else json.loads(args.matrix)
        traces = []
        result = decide(B,traces)
        if args.trace:
            print(json.dumps(traces,indent=2))
        print('YES' if result else 'NO')
    except (TypeError,ValueError) as exc:
        parser.error(str(exc))
