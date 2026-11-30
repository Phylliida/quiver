#!/usr/bin/env python3
"""Differential test of the Lean deciders against the exact Python decider (mutation_acyclic.py).

  python3 scripts/diff_decide.py gen N SEED OUT.json      # random connected inputs + Python answers
  python3 scripts/diff_decide.py lean IN.json OUT.lean MODE  # Lean file: MODE = unit (decideUnitC on all inputs)
                                                             #            or poly (decidePoly on the listed inputs)
  python3 scripts/diff_decide.py compare IN.json UNIT.txt [POLY.txt]

Inputs: (A) random skew matrices, n = 2..4, entries in [-2, 2] (some with a 3); (B) random acyclic quivers,
n = 2..5, weights 0..2 (rarely 3), followed by 0..6 random mutations (the seed is kept, so the type
finite/affine (Cartan form PSD) is known). Only connected inputs are kept.
"""
import sys, json, random, itertools, os
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..'))


def mutate(B, k):
    n = len(B)
    pos = lambda x: max(x, 0)
    return [[-B[i][j] if (i == k or j == k) else
             B[i][j] + pos(B[i][k]) * pos(B[k][j]) - pos(-B[i][k]) * pos(-B[k][j]) for j in range(n)] for i in range(n)]


def connected(B):
    n = len(B); seen = {0}; stack = [0]
    while stack:
        i = stack.pop()
        for j in range(n):
            if B[i][j] != 0 and j not in seen:
                seen.add(j); stack.append(j)
    return len(seen) == n


def det(M):
    M = [[Fraction(x) for x in r] for r in M]; n = len(M); d = Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None: return Fraction(0)
        if p != c: M[c], M[p] = M[p], M[c]; d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return d


def cartan_psd(Q):
    n = len(Q)
    C = [[2 if i == j else -abs(Q[i][j]) for j in range(n)] for i in range(n)]
    for r in range(1, n + 1):
        for S in itertools.combinations(range(n), r):
            if det([[C[i][j] for j in S] for i in S]) < 0: return False
    return True


def gen(N, seed):
    rnd = random.Random(seed); out = []
    while len(out) < N:
        if rnd.random() < 0.4:
            n = rnd.randint(2, 4)
            B = [[0] * n for _ in range(n)]
            for i in range(n):
                for j in range(i + 1, n):
                    v = rnd.choice([-2, -1, -1, 0, 0, 1, 1, 2] + ([3, -3] if rnd.random() < 0.1 else []))
                    B[i][j] = v; B[j][i] = -v
            if connected(B): out.append({'kind': 'A', 'B': B})
        else:
            n = rnd.randint(2, 5)
            Q = [[0] * n for _ in range(n)]
            for i in range(n):
                for j in range(i + 1, n):
                    v = rnd.choice([0, 0, 1, 1, 1, 2] + ([3] if rnd.random() < 0.05 else []))
                    Q[i][j] = v; Q[j][i] = -v
            if not connected(Q): continue
            B = Q
            for _ in range(rnd.randint(0, 6)):
                B = mutate(B, rnd.randrange(n))
            if max(abs(x) for r in B for x in r) > 12: continue
            out.append({'kind': 'B', 'B': B, 'seed': Q, 'psd': cartan_psd(Q)})
    import mutation_acyclic as ma
    for t in out:
        r = ma.decide(t['B'])
        t['py'] = str(r).startswith('Result(YES')
        t['py_reason'] = str(r)
    return out


def lean_file(inputs, mode, idx=None):
    sel = range(len(inputs)) if idx is None else idx
    raw = ';'.join(','.join(str(x) for r in inputs[i]['B'] for x in r) for i in sel)
    f = 'decideUnitC' if mode == 'unit' else 'decidePoly'
    return f"""import QuiverMutation.DecideFinal
open QuiverMutation
def toMat (rows : List (List ℤ)) : Mat rows.length := fun i j => (rows.getD i.val []).getD j.val 0
def ans (rows : List (List ℤ)) : Bool := ({f} (toMat rows)).val
def parseMat (s : String) : List (List ℤ) :=
  let xs := (s.splitOn ",").map fun t => (t.toInt?).getD 0
  let n := Nat.sqrt xs.length
  (List.range n).map fun i => (xs.drop (i * n)).take n
def raw : String := "{raw}"
def inputs : List (List (List ℤ)) := ((raw.splitOn ";").filter (· ≠ "")).map parseMat
#eval! IO.println (String.join ((inputs.map ans).map fun b => if b then "1" else "0"))
"""


def main():
    cmd = sys.argv[1]
    if cmd == 'gen':
        N, seed, out = int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
        json.dump(gen(N, seed), open(out, 'w'))
    elif cmd == 'lean':
        inputs = json.load(open(sys.argv[2])); mode = sys.argv[4]
        idx = None
        if mode == 'poly':
            unit = parse(open(sys.argv[5]).read())
            idx = [i for i, u in enumerate(unit) if u]
        open(sys.argv[3], 'w').write(lean_file(inputs, mode, idx))
        if idx is not None: json.dump(idx, open(sys.argv[3] + '.idx', 'w'))
    elif cmd == 'compare':
        inputs = json.load(open(sys.argv[2])); unit = parse(open(sys.argv[3]).read())
        poly = parse(open(sys.argv[4]).read()) if len(sys.argv) > 4 else None
        idx = json.load(open(sys.argv[4].replace('.out', '.lean.idx'))) if poly is not None else []
        report(inputs, unit, poly, idx)


def parse(txt):
    line = [l for l in txt.splitlines() if l and set(l.strip()) <= {'0', '1'}][-1].strip()
    return [c == '1' for c in line]


def report(inputs, unit, poly, idx):
    assert len(unit) == len(inputs)
    unsound = [i for i, t in enumerate(inputs) if unit[i] and not t['py']]
    incomplete = [i for i, t in enumerate(inputs) if t['kind'] == 'B' and t['psd'] and not unit[i]]
    print(f"inputs: {len(inputs)} (A: {sum(t['kind']=='A' for t in inputs)}, B: {sum(t['kind']=='B' for t in inputs)})")
    print(f"Python YES: {sum(t['py'] for t in inputs)}, decideUnitC true: {sum(unit)}")
    print(f"decideUnitC true but Python NO (unsound): {len(unsound)}")
    print(f"finite/affine seeds (PSD) with decideUnitC false (incomplete): {len(incomplete)}")
    kb = [t for t in inputs if t['kind'] == 'B']
    print(f"kind B: PSD {sum(t['psd'] for t in kb)}, wild {sum(not t['psd'] for t in kb)}; "
          f"wild with decideUnitC true: {sum(1 for i, t in enumerate(inputs) if t['kind']=='B' and not t['psd'] and unit[i])}")
    for i in unsound + incomplete:
        print('  DISAGREE', i, inputs[i])
    if poly is not None:
        dis = [(i, p) for i, p in zip(idx, poly) if p != inputs[i]['py']]
        print(f"decidePoly evaluated on {len(idx)} inputs (those with decideUnitC true): "
              f"{len(idx) - len(dis)} agree with Python, {len(dis)} disagree")
        for i, p in dis: print('  DISAGREE decidePoly', i, p, inputs[i])


if __name__ == '__main__':
    main()
