import json, sys, collections, statistics
recs = [json.loads(l) for l in open(sys.argv[1])]
recs = [r for r in recs if not r.get('skip')]
print('instances', len(recs))
cert_steps = []; non_steps = []; caps = collections.Counter(); kinds = collections.Counter(); lor = collections.Counter()
acc_non = []; long_non = []
for r in recs:
    for o in r['orders']:
        if o.get('type') != 'wild': continue
        certifies = any(x.get('m') is not None for x in o['runs'])
        for x in o['runs']:
            kinds[(certifies, x['kind'], x.get('tri'))] += 1
            lor[(o['neg'], x['kind'])] += 1
            if certifies: cert_steps.append(x['steps'])
            else:
                non_steps.append(x['steps'] if x['kind'] != 'cap' else 10 ** 9); acc_non.append((x['steps'], x['acc_it'], x['kind'], x['acc_kind']))
                if x['kind'] == 'cap': long_non.append((r['B'], o['order'], o['neg'], o['inLambda']))
print('certifying orders: runs %d, max steps %d, mean %.1f' % (len(cert_steps), max(cert_steps), statistics.mean(cert_steps)))
ns = [s for s in non_steps if s < 10 ** 9]
print('non-certifying wild orders: runs %d, caps %d, max finite steps %d, mean %.1f, >100 steps: %d' % (len(non_steps), len(non_steps) - len(ns), max(ns), statistics.mean(ns), sum(1 for s in ns if s > 100)))
print('kinds (certifies, kind, tri):', sorted(kinds.items(), key=str))
print('(#neg eigenvalues of sym U, kind):', sorted(lor.items()))
print('cap cases (B, order, neg, inLambda) first 10:', long_non[:10])
print('cap cases inLambda:', collections.Counter(x[3] for x in long_non))
# accelerated on non-certifying
caps_acc = sum(1 for a, b, k, ka in acc_non if ka == 'cap')
print('accelerated at non-certifying orders: caps %d (greedy caps %d)' % (caps_acc, sum(1 for a, b, k, ka in acc_non if k == 'cap')))
