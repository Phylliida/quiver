"""End-state check: modes a and ab must reproduce the baseline (mode 0) exactly: same outcome, same final basis W,
same number of plain moves. Runs with check=True (G upper unitriangular, G = W U W^T after every Euclid run).
usage: verify_endstates.py IN.jsonl [maxX] [rel] [U]   (U: descend at the built companion, identity order)"""
import sys, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import accel_descent as AD
from accel_descent import SL

def main():
    inp = sys.argv[1]; maxX = int(sys.argv[2]) if len(sys.argv) > 2 else 24; rel = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    tot = bad = skipped = 0; fired = dict(euclid=0, ff=0)
    for l in open(inp):
        d = json.loads(l)
        if d['X'] > maxX: continue
        if len(sys.argv) > 4 and sys.argv[4] == 'U':
            od = AD.M.ExactOrder(d['B'], tuple(range(len(d['B']))))
            if od.type != 'wild': continue
        else:
            sel = SL.select(d['B'])
            if sel.get('type') != 'wild' or sel.get('status') == 'nolambda' or sel['+']['status'] != 'pass': continue
            od = sel['+']['od']
        res = {}
        for mode in ('0', 'a', 'ab'):
            out, e = AD.descend(od, mode, rel, check=True, cap_time=60, cap_plain=300000 if mode == '0' else None)
            res[mode] = (out, e.W, e.plain, e)
        if res['0'][0] == 'CAP': skipped += 1; continue
        tot += 1
        fired['euclid'] += res['a'][3].n_euclid > 0; fired['ff'] += res['ab'][3].n_ff > 0
        for mode in ('a', 'ab'):
            if res[mode][:3] != res['0'][:3]:
                bad += 1
                print('MISMATCH', d['id'], mode, res[mode][0], res['0'][0], res[mode][2], res['0'][2], flush=True)
    print('end-state check %s rel=%+d: %d compared, %d mismatches, %d skipped (baseline CAP); runs where (a) fired %d, (b) fired %d'
          % (inp, rel, tot, bad, skipped, fired['euclid'], fired['ff']))

main()
