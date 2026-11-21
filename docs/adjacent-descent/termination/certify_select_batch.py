"""Try the Theorem 10.1 certificate on every kerB SELECT suspect whose block ends at position n-1 (s = alg)."""
import sys, ast, glob, io, contextlib
sys.path.insert(0, '.')
import certify_select as CS
from mpmath import iv
seen = {}
for f in sorted(glob.glob('ffh/sel_kerB_*.log')):
    for line in open(f):
        if not line.startswith('SUSPECT'): continue
        i = line.index('[['); j = line.index(']]', i) + 2; B = ast.literal_eval(line[i:j]); seen[str(B)] = B
ok = 0; tried = 0
for key, B in sorted(seen.items()):
    n = len(B); buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            CS.tail_block(B, 'alg', iv.mpf(2) ** (iv.mpf(1) / (2 * (n + 1))), Tmax=300)
        res = 'CERTIFIED'; ok += 1
    except AssertionError as e:
        res = 'no: ' + str(e)[:90]
    except Exception as e:
        res = 'error: ' + type(e).__name__ + ' ' + str(e)[:60]
    tried += 1
    T = [l for l in buf.getvalue().splitlines() if 'hold at T' in l]
    print(res, '| n', n, B, '|', T[0].strip()[:120] if T else '', flush=True)
print('certified', ok, 'of', tried)
