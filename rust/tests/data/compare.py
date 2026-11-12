import sys, json
py = [json.loads(l) for l in open(sys.argv[1])]; js = [json.loads(l) for l in open(sys.argv[2])]
assert len(py) == len(js), (len(py), len(js))
bad = 0; pathdiff = 0; yes = 0; tp = tj = 0; worst = (0, 0, None)
for a, b in zip(py, js):
    assert a['u'] == b['u']
    tp += a['seconds']; tj += b['seconds']
    if b['seconds'] > worst[1]: worst = (a['seconds'], b['seconds'], a['u'])
    ok = a['answer'] == b['answer'] and len(a['comps']) == len(b['comps'])
    for ca, cb in zip(a['comps'], b['comps']):
        ok = ok and ca['answer'] == cb['answer'] and ca['vertices'] == cb['vertices'] and ca.get('kind') == cb.get('kind')
        if ca['answer'] == 'YES':
            yes += 1
            ok = ok and cb['applied_ok'] and ca['cls'] == cb['cls']
            if ca['path'] != cb['path'] or ca['end'] != cb['end'] or ca.get('acyclic') != cb.get('acyclic') or ca.get('m') != cb.get('m') or ca.get('s') != cb.get('s'): pathdiff += 1
        ok = ok and ca['reason'] == cb['reason']
    if not ok:
        bad += 1; print('DISAGREE', a['u'], a['answer'], b['answer'])
print('%s: %d cases, %d disagreements, %d YES components, %d with different path/cert; time py %.2fs js %.2fs; worst js %.2fs (py %.2fs) at %s'
      % (sys.argv[1], len(py), bad, yes, pathdiff, tp, tj, worst[1], worst[0], worst[2]))
