import json, sys, collections
recs=[json.loads(l) for l in open(sys.argv[1])]
done=[r for r in recs if 'res' in r]
print(len(recs), 'done', len(done), 'skipped', sum(1 for r in recs if 'skip' in r))
worst=[]; bad=collections.Counter()
for r in done:
    for tag,v in r['res'].items():
        if 'runs' not in v: bad[(tag, str(v))]+=1; continue
        for run in v['runs']:
            worst.append((run[1], r['kind'], r['n'], r['log10beta'], run[0], run[2], run[3], run[4], tag, r['seed']))
            if run[3]!='obtuse' or run[4] is False: bad[('run',run[3],run[4])]+=1
worst.sort(reverse=True)
for w in worst[:30]: print(w)
print(bad)
tab=collections.defaultdict(list)
for w in worst: tab[(w[2], int(w[3]//10)*10)].append(w[0])
for k in sorted(tab): print(k, len(tab[k]), max(tab[k]), round(sum(tab[k])/len(tab[k]),1))
