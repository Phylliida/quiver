"""analysis of T6 coverage outputs. usage: python3 an_t6.py FILE [expected-NO-only]"""
import sys, json
from collections import Counter

ORDER = ['lam', 'sub3', 'markov', 'det', 'spec', 'cox', 'G', 'subn1']

def final(r):
    dw = r.get('dw', ['ERR'])
    if dw[0] in ('YES', 'NO'):
        if dw[0] == 'NO' and dw[1] == 'rule':
            return 'NO' if r.get('caps') in ('NO-rule', 'NO-cox', 'NO-lam') else 'NO(5000cap)'
        return dw[0]
    if dw[0] == 'UNIT': return 'UNIT-' + r.get('finite', '?')
    if dw[0] == 'UNKNOWN': return 'NO' if r.get('caps') == 'NO-rule' else 'UNKNOWN(caps:%s)' % r.get('caps')
    return dw[0]

def main(f):
    recs = [json.loads(l) for l in open(f)]
    errs = [r for r in recs if 'err' in r]
    dec = Counter(final(r) for r in recs if 'err' not in r)
    print(f.split('/')[-1], 'inputs', len(recs), 'errors', len(errs), 'decisions', dict(dec))
    no = [r for r in recs if 'err' not in r and final(r) in ('NO', 'UNIT-NO')]
    yes = [r for r in recs if 'err' not in r and final(r).startswith('YES') or final(r) == 'UNIT-YES']
    # soundness check: no filter fires on YES inputs
    bad = [r['u'] for r in yes if any(r['filters'].get(k) for k in ORDER)]
    if bad: print('  !!! filter fired on YES input:', bad[:5])
    alone = Counter(); first = Counter(); resid = 0
    for r in no:
        fl = r['filters']
        for k in ORDER:
            if fl.get(k): alone[k] += 1
        for k in ORDER:
            if fl.get(k): first[k] += 1; break
        else:
            first['descents(rule)' if r.get('caps') == 'NO-rule' else ('finite' if final(r) == 'UNIT-NO' else 'other')] += 1
    print('  NO inputs', len(no))
    print('  each filter alone:', {k: alone[k] for k in ORDER})
    print('  first filter firing (order %s):' % ORDER, dict(first))
    cm = [r['caps_max'] for r in no if r.get('caps_max') is not None]
    if cm:
        cm.sort(); print('  NO inputs needing descents: %d; max per-input cap: median %d, max %d; caps rule outcomes %s' % (
            len(cm), cm[len(cm) // 2], cm[-1], dict(Counter(tuple(r.get('caps_out', [])) for r in no if r.get('caps_max') is not None))))
    secs = sorted(r['sec'] for r in recs if 'sec' in r)
    if secs: print('  time per input: median %.2f s, max %.2f s' % (secs[len(secs) // 2], secs[-1]))

if __name__ == '__main__':
    for f in sys.argv[1:]: main(f)
