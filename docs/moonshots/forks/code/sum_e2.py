import json, sys
rows=[json.loads(l) for l in open(sys.argv[1])]
print('classes', len(rows), 'finite', sum(r['finite'] for r in rows))
for P in 'WMS':
  nh=sum(1 for r in rows if r[P]['humps']>0); nl=sum(1 for r in rows if r[P]['locmin']>0)
  print(P, 'classes with humps', nh, 'with local minima', nl)
  if P in 'WM':
    top=sorted([r for r in rows if r[P]['humps']], key=lambda r:-r[P]['maxexcess'])[:5]
    for r in top: print('   ', r['seed'], 'excess', r[P]['maxexcess'], 'at P=', r[P]['exP'], r[P]['ex'], 'ratio', round(r[P]['maxratio'],2), r[P]['rxP'])
