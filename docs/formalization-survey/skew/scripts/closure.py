import os,re,sys
root='/home/bepis/math/quiver-mutation/lean'
def path(m): return os.path.join(root, m.replace('.','/')+'.lean')
seen={}
stack=[sys.argv[1]]
while stack:
    m=stack.pop()
    if m in seen or not m.startswith('QuiverMutation'): continue
    p=path(m)
    if not os.path.exists(p): seen[m]=(0,[]); continue
    src=open(p).read()
    imps=re.findall(r'^import\s+(\S+)',src,re.M)
    seen[m]=(src.count('\n'),imps)
    stack+=imps
tot=sum(v[0] for v in seen.values())
print(len(seen),'modules',tot,'lines')
skew=[m for m,v in seen.items() if 'IsSkew' in open(path(m)).read()] if True else []
print(len(skew),'mention IsSkew')
if len(sys.argv)>2:
    for m in sorted(seen): print(seen[m][0], m)
