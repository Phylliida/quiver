import json, sys, collections
rows=[json.loads(l) for l in open(sys.argv[1])]
g=collections.defaultdict(list)
for r in rows: g[(r['n'],r['L'])].append(r)
print('n L  count  ans  visited(med/max)  depth(max)  pathlen(mean)/walk(mean)  sec(max)  Mq(max)')
for k in sorted(g):
  rs=g[k]; v=sorted(r['visited'] or 0 for r in rs)
  ans=collections.Counter(r['answer'] for r in rs)
  pl=[r['pathlen'] for r in rs if r['pathlen'] is not None]; wl=[len(r['walk']) for r in rs]
  print(k, len(rs), dict(ans), v[len(v)//2], v[-1], max(r['depth'] or 0 for r in rs), round(sum(pl)/max(1,len(pl)),1), round(sum(wl)/len(wl),1), max(r['sec'] for r in rs), max(r['Mq'] for r in rs))
