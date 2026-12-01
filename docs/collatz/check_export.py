#!/usr/bin/env python3
"""Check the JSON exports of `lake exe collatzquiver` (lean/QuiverMutation/Exec/ExportCollatz.lean).

Run (from anywhere):  python3 -I docs/collatz/check_export.py [path/to/collatzquiver]

Checks, for the stage-2 (SC2, default) and stage-1 (SC1, --sc1) architectures:
  * the expected size N (196 / 199), skew-symmetry, all entries even, the reported max_digits;
  * the header fields (architecture, n, kind, theorem, evaluator, spelling, frozen/data indices);
  * source and target differ only in the data-vertex rows and columns (and do differ there);
  * the binary and unary spellings give identical targets for n = 0, 1 (the words coincide) and
    different targets (data rows only) for n = 3, 27;
  * SC1 and SC2 targets have proportional data rows on the main columns (same data rows d, different
    frozen scales 2 p: SC1 p = 7 + idx, SC2 p = 4613 + 2 idx) -- two different Lean code paths;
  * a few entries against `#eval`s of the raw (committed, exponential-time) definitions, where those
    terminate: `Collatz/Fast2.lean` (SC2) and `Collatz/Quiver.lean` (SC1), and the 192-digit data entry of the
    SC1 unary target n = 1 computed by `Quiver.lean`'s separately proven evaluator `collatzTargetFast`;
  * n = 1, 3, 27, 0 run (plus 2^20 and 10^9 in binary), with sizes and wall times reported.
Python's int <-> str conversion limit is lifted (entries have thousands of digits).
"""
import json
import os
import subprocess
import sys
import tempfile
import time

sys.set_int_max_str_digits(0)

HERE = os.path.dirname(os.path.abspath(__file__))
EXE = sys.argv[1] if len(sys.argv) > 1 else os.path.normpath(
    os.path.join(HERE, '..', '..', 'lean', '.lake', 'build', 'bin', 'collatzquiver'))

FAILS = []


def check(cond, msg):
    if not cond:
        FAILS.append(msg)
        print('FAIL:', msg)


def export(args):
    with tempfile.TemporaryDirectory() as d:
        out = os.path.join(d, 'q.json')
        t0 = time.monotonic()
        p = subprocess.run([EXE, *args, '--out', out], capture_output=True, text=True)
        wall = time.monotonic() - t0
        if p.returncode != 0:
            raise SystemExit(f'export {args} failed: {p.stderr}')
        size = os.path.getsize(out)
        with open(out) as f:
            doc = json.load(f)
    return doc, wall, size


def check_basic(doc, N, label):
    B = doc['matrix']
    check(doc['N'] == N and len(B) == N and all(len(r) == N for r in B), f'{label}: size {doc["N"]} != {N}')
    skew = all(B[i][j] == -B[j][i] for i in range(N) for j in range(N))
    check(skew, f'{label}: not skew-symmetric')
    even = all(x % 2 == 0 for r in B for x in r)
    check(even, f'{label}: odd entry')
    md = max(len(str(abs(x))) for r in B for x in r)
    check(md == doc['max_digits'], f'{label}: max_digits {doc["max_digits"]} != {md}')
    return md


def differing(A, B):
    N = len(A)
    return {(i, j) for i in range(N) for j in range(N) if A[i][j] != B[i][j]}


def main():
    print('executable:', EXE)
    p = subprocess.run([EXE], capture_output=True, text=True)
    check(p.returncode == 1 and 'usage' in p.stderr, 'no-argument call should print usage and exit 1')

    table = []
    docs = {}
    runs = [
        ('SC2', 'source', None, []),
        ('SC1', 'source', None, ['--sc1']),
    ]
    for n in [1, 3, 27, 0]:
        runs.append(('SC2', 'binary', n, []))
        runs.append(('SC2', 'unary', n, ['--unary']))
        runs.append(('SC1', 'binary', n, ['--sc1']))
        runs.append(('SC1', 'unary', n, ['--sc1', '--unary']))
    for n in [2 ** 20, 10 ** 9]:
        runs.append(('SC2', 'binary', n, []))
    for arch, spell, n, flags in runs:
        args = (['--source'] if n is None else [str(n)]) + flags
        doc, wall, size = export(args)
        N = 196 if arch == 'SC2' else 199
        label = f'{arch} {spell if n is not None else ""} {"source" if n is None else f"n={n}"}'
        md = check_basic(doc, N, label)
        # header
        check(doc['architecture'] == arch, f'{label}: architecture')
        check(doc['kind'] == ('source' if n is None else 'target'), f'{label}: kind')
        check(doc['n'] == n, f'{label}: n')
        thm = {('SC2', 'binary'): 'Collatz.collatz_quiverBinSC2_iff',
               ('SC2', 'unary'): 'Collatz.collatz_quiverSC2_iff',
               ('SC1', 'binary'): 'Collatz.collatz_quiverBin_iff',
               ('SC1', 'unary'): "Collatz.collatz_quiver_iff'"}
        if n is not None:
            check(doc['theorem'] == thm[(arch, spell)], f'{label}: theorem {doc["theorem"]}')
            check(doc['spelling'].startswith(spell), f'{label}: spelling')
        data = list(range(192, 196)) if arch == 'SC2' else list(range(194, 198))
        frozen = data if arch == 'SC2' else list(range(192, 198))
        check(doc['data'] == data and doc['frozen'] == frozen, f'{label}: data/frozen indices')
        if arch == 'SC1':
            check(doc['guard'] == [198], f'{label}: guard index')
        docs[(arch, spell if n is not None else 'source', n)] = doc
        table.append((label, N, md, size, wall))

    # source vs targets: differences only in data rows/columns, and present there
    for arch in ['SC2', 'SC1']:
        src = docs[(arch, 'source', None)]['matrix']
        data = set(range(192, 196)) if arch == 'SC2' else set(range(194, 198))
        for (a, spell, n), doc in docs.items():
            if a != arch or spell == 'source':
                continue
            dif = differing(src, doc['matrix'])
            check(all(i in data or j in data for i, j in dif), f'{arch} {spell} n={n}: difference outside data rows')
            rows = {i for i, j in dif if i in data}
            check(rows == data, f'{arch} {spell} n={n}: data rows that differ: {sorted(rows)}')
    # binary vs unary
    for arch in ['SC2', 'SC1']:
        for n in [0, 1]:
            check(docs[(arch, 'binary', n)]['matrix'] == docs[(arch, 'unary', n)]['matrix'],
                  f'{arch} n={n}: binary and unary targets should coincide')
        for n in [3, 27]:
            dif = differing(docs[(arch, 'binary', n)]['matrix'], docs[(arch, 'unary', n)]['matrix'])
            data = set(range(192, 196)) if arch == 'SC2' else set(range(194, 198))
            check(dif and all(i in data or j in data for i, j in dif),
                  f'{arch} n={n}: binary vs unary should differ exactly in data rows/columns')
    # SC1 / SC2 data rows are proportional on the main columns
    for key2 in [k for k in docs if k[0] == 'SC2' and k[1] != 'source' and k[2] in (0, 1, 3, 27)] + [('SC2', 'source', None)]:
        key1 = ('SC1',) + key2[1:]
        A, B = docs[key2]['matrix'], docs[key1]['matrix']
        for idx in range(4):
            ok = all(A[192 + idx][j] * (7 + idx) == B[194 + idx][j] * (4613 + 2 * idx) for j in range(192))
            check(ok, f'{key2}: SC1/SC2 data row {idx} not proportional')

    # raw-definition cross-checks (#eval of the committed definitions)
    raw = {
        ('SC2', 'source', None): [(0, 5, -6), (4, 9, -104), (4, 13, -168), (192, 0, 18452), (192, 1, 18452),
                                  (195, 20, 461900), (192, 193, 170311960), (193, 192, -170311960)],
        ('SC2', 'unary', 3): [(0, 5, -6), (4, 13, -168), (192, 193, 170311960)],
        ('SC1', 'source', None): [(0, 5, -4), (4, 9, -4), (192, 0, 20), (193, 6, -48), (194, 0, 28),
                                  (197, 21, 1000), (198, 194, 308), (194, 195, 448)],
        ('SC1', 'unary', 3): [(0, 5, -4), (192, 0, 20), (198, 194, 308)],
    }
    x = int('274447725968874657833220126924702363064156258165884926085805716181961086848358613580159374408091618944'
            '282869561493196598277209664521664522283153889371707898687393165596888396517330452459028508')
    y = int('189264080894565650049412530415122056837701534903464992564420395934863459326943118620823044912808557128'
            '63303580107612816862555955671446159438894104391783778206432747956007121306595478460169988')
    raw[('SC1', 'unary', 1)] = [(194, j, v) for j, v in enumerate([x, x, -x, -x, -y, -y, y, y])]
    raw[('SC1', 'source', None)] += [(194, j, v) for j, v in enumerate([28, 28, -28, -28, 252, 252, -252, -252])]
    nraw = 0
    for key, entries in raw.items():
        B = docs[key]['matrix']
        for i, j, v in entries:
            check(B[i][j] == v, f'{key}: entry ({i},{j}) = {B[i][j]}, raw #eval gives {v}')
            nraw += 1
    print(f'raw-definition cross-checks: {nraw} entries')

    print(f'{"export":32} {"N":>4} {"max digits":>10} {"bytes":>10} {"wall s":>7}')
    for label, N, md, size, wall in table:
        print(f'{label:32} {N:4} {md:10} {size:10} {wall:7.2f}')
    if FAILS:
        print(f'{len(FAILS)} FAILURES')
        sys.exit(1)
    print('ALL CHECKS PASSED')


if __name__ == '__main__':
    main()
