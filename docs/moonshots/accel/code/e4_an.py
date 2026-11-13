import json, sys, collections
recs=[json.loads(l) for l in open(sys.argv[1])]
done=[r for r in recs if 'res' in r]
print(len(recs),'done',len(done))
rows=[]; bad=collections.Counter()
for r in done:
    for tag,v in r['res'].items():
        if not isinstance(v,list): continue
        for x in v:
            x.update(n=r['n'], lb=r['log10beta'], seed=r['seed'], tag=tag); rows.append(x)
            if x['kind']!='obtuse' or not x['same']: bad[(x['kind'],x['same'])]+=1
print('bad',bad)
print('max it algn', max(x['it'] for x in rows), 'max acc', max(x['acc'] for x in rows))
print('algn > acc:', sum(1 for x in rows if x['it']>x['acc']), 'of', len(rows))
# thick vs psi0/log2
import math
viol=[x for x in rows if x['thick'] > x['psi0']/math.log(2)+1e-9]; print('thick > psi0/log2 violations', len(viol))
print('max thick/(psi0/log2)', max(x['thick']/(x['psi0']/math.log(2)) for x in rows if x['psi0']>0))
tab=collections.defaultdict(list)
for x in rows: tab[x['n']].append(x)
for n in sorted(tab):
    L=tab[n]
    print(n, len(L), 'it max/mean %d/%.1f'%(max(x['it'] for x in L), sum(x['it'] for x in L)/len(L)),
          'acc %d/%.1f'%(max(x['acc'] for x in L), sum(x['acc'] for x in L)/len(L)),
          'thin max %d'%max(x['thin'] for x in L), 'maxphase %d'%max(x['maxphase'] for x in L),
          'nphase max %d'%max(x['nphase'] for x in L), 'jumps max %d'%max(x['jumps'] for x in L))
w=sorted(rows,key=lambda x:-x['it'])[:8]
for x in w: print(x)
