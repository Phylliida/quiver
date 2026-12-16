import json, gzip, base64, re, html, os,sys,hashlib,itertools
from pathlib import Path
from collections import Counter
import datetime
ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
T=Path(sys.argv[1]); K=Path(os.environ['KT']); P='QuiverMutation.Plane.'
rows=[json.loads(x) for x in (T/'decls.jsonl').open()];byname={row[0]:row for row in rows};rows=list(byname.values());names={v[0]:i for i,v in enumerate(rows)}
mods={v[1] for v in rows if v[7]}
if (T/'mods.txt').exists():mods.update((T/'mods.txt').read_text().splitlines())
def src(m):return T/'src'/(m.replace('.','/')+'.lean')
files={m:src(m).read_text() for m in sorted(mods)}
# Also include modules without any declarations, where imported.
while True:
 more={m for s in files.values() for m in re.findall(r'^import (QuiverMutation\.[\w.]+)',s,re.M)}-files.keys()
 if not more:break
 for m in more:files[m]=src(m).read_text()
roots,missing=json.loads((T/'roots.json').read_text())
for m in missing:
 files[m[:-5].replace('/','.')]=(T/'src'/m).read_text()
assert not (set(roots)-set(files))
index={k:i for i,k in enumerate(sorted(files))}; source=[files[m] for m in index];d=[];unresolved=set(); ranges={}; all_lines=[s.splitlines() for s in source]
for j,(name,mod,kind,rg,edges,sig,ty,local) in enumerate(rows):
 if local:
  mid=index[mod];unresolved.update(set(edges)-names.keys())
  if rg:
   a,b,c=rg[:3];assert 1<=a<=c<=b<=len(all_lines[mid])+1,(name,a,b,c,len(all_lines[mid]))
   ranges[name]=rg
 else:mid=mod
 d.append([name,mid,kind,rg or [],[names[e] for e in edges if e in names],[names[e] for e in sig if e in names],ty])
assert not unresolved,unresolved
# Lean creates proof fragments, matcher auxiliaries and sometimes recursive groups. Preserve all of them.
for j,rec in enumerate(d):
 n,m,k,r,e,sg,t=rec
 if type(m)!=int:continue
 a=n
 if not r:
  while '.' in a and a not in ranges:a=a.rsplit('.',1)[0]
  if a in ranges and byname[a][1]==byname[n][1]:rec.append(names[a])
# condensed graph human and formal references
paper={};linksn={}
for ln,line in enumerate(Path('paper.txt').read_text().splitlines()):
 if not line:continue
 if line.startswith('% '):section=line[2:];continue
 if line[0] in '#@':
  first=line[0]; data=line[1:].split('|');id,title=data[:2];assert id not in paper
  v=paper[id]={'title':title,'section':section,'body':'','proof':'','deps':[],'formal':[]}
  if first=='#':
   _,_,v['type'],v['ref'],dep,f=(data+[''])[:6];v['deps']=dep.split()
  else:
   _,_,v['ref'],a,v['pub'],f=data;v.update(url=a if '://' in a else 'https://arxiv.org/abs/'+a,type='Citation')
  linksn[id]=f.split();continue
 field='proof' if line.startswith('> ') else 'body'
 v[field]+= ('\n\n' if v[field] else '') + (line[2:] if field=='proof' else line)
# Definitions are reading aids, not extra hypotheses or proof nodes.
glossary={}
for line in Path('glossary.txt').read_text().splitlines():
 if not line:continue
 if line.startswith('% '):section=line[2:];continue
 if line.startswith('@'):
  key,title,symbol,aliases=line[1:].split('|');assert key not in glossary
  g=glossary[key]=dict(title=title,symbol=symbol,section=section,aliases=aliases.split(';'),body='');continue
 g['body']+=('\n\n' if g['body'] else '')+line
for line in Path('context.txt').read_text().splitlines():
 if not line.strip():continue
 key,*vocab=line.split();assert key in paper and 'terms' not in paper[key], key
 assert vocab and not set(vocab)-glossary.keys(),(key,vocab)
 paper[key]['terms']=vocab
assert all('terms' in v for v in paper.values()),[i for i,v in paper.items() if 'terms' not in v]
assert {k for v in paper.values() for k in v['terms']}==glossary.keys()
for id,v in paper.items():
 if v.get('url'):assert not v['proof']
 for part in (v['body'],v['proof']):
  for para in part.split('\n\n'):assert para.count('$')%2==0 and para.count('**')%2==0,(id,para)

# Additional nearby formal interfaces, only when present. These are navigation, not axiom statements.
for i,g in {'checks':'Free.classify_spec Free.Admissible Free.guard_true','three':'Free.ban_ok','must':'Free.reduce_of_checks','epochs':'Free.terminates Free.reduce_cost','freeze':'Free.touched','projtime':'Free.Fees.cost Free.run_cost Free.trial_cost Free.verify_cost Free.divideC_spec','barrier':'Free.completed','sweeps':'Free.Device.go','yes':'Free.trial_sound','main':'Free.projected_in_P Free.projectedC_iff Free.projectedC_cost Free.components_iff Free.realGeometry Free.sound FreeGame.game_iff direct_iff direct_in_P','finite':'FreeGame.game_iff Laurent.reserved','cross':'Free.Device.cross','polydata':'Bit.det_cost','procedure':'Free.components direct staged','twotest':'select_exists_lambda_cls','runtime':'Free.projectedC_cost Free.components_cost Free.trial_cost direct_in_P','brt':'mono_or_epi','is':'reflSeq_isRealRoot','seven':'admissible_unique cGram_admissible','nev':'neville_fn','box':'Chart.boxed','seed':'speyerThomas','projsize':'Free.initial_scale Free.limit Free.projectedC_cost Free.divideC_spec','etrule':'Bit.query_cost','marked':'thmP','inertia':'Laurent.branch_spec','gamefree':'FreeGame.play_eq FreeGame.clear_eq','yes':'Free.trial_sound Free.sound','guardtime':'directC_val direct_in_P','onesign':'Free.solid_root Free.solid_diff'}.items():linksn[i]+=g.split()
for i,v in paper.items():
 for j in v['deps']:assert j[0]==':' or j in paper,(i,j)
 assert v['body'],i
 if v['type'] not in ['Citation','Definition','Algorithm']:assert v['proof'],i
 for l in linksn[i]:
  l={'game_sound':'Laurent.game_sound','proposal':'Bit.proposal','select':'Plane.select','step':'Plane.step','sweep':'Plane.sweep','guard_valid':'Plane.guard_valid','check_sound':'Plane.check_sound'}.get(l,l)
  c=[k for k in names if k.endswith('.'+l) and byname[k][7]]
  if not c:raise ValueError(('unresolved Lean cross-reference',i,l))
  q=min(c,key=lambda k:(k.count('.'),len(k)))
  if names[q] not in v['formal']:v['formal'].append(names[q])
for v in paper.values():
 v['body']=v['body'].replace('changes to a zero vector’s label-column (a root of height zero)','changes to a frozen column (a root of height zero)')
# permit browser builds from a moving workspace, but never mark a missing entry point as included
track=['Free.Scalar.all_descents_seven','Free.Scalar.descent_seven','Free.Scalar.descents_spec','Free.Scalar.loop_pay','Free.Scalar.paid','Free.sharp_start','Free.Scalar.bit_meter_not_linear','Free.Sample.one_sample','Free.Sample.exact_sign','Free.Ledger.Account.next','Free.Sample.bills','V3.order_complete','V3.passing','V3.all_paths','V3.step','V3.wall_tail','V3.positive_solve','V3.recover','Laurent.order_complete','Free.projected_in_P','Free.projectedC_iff','Free.projectedC_cost','Free.components_cost','Free.trial_cost','Free.degree','Free.components_iff','Free.realGeometry','Free.bounds','Free.Solid.floor','Free.diff_nonneg','Free.iff_of_geometry','Free.RealGeometry','Free.Bounds','Free.periods','Free.cofactor','Free.space_bounds','direct_in_P','direct_iff','staged_iff','directC_bit_bound','Free.sound','Free.reduce_of_checks','Free.Admissible','Free.terminates','FreeGame.game_iff','FreeGame.game_cost','Projected.Epochs.bound','direct_eq_staged','anchored_atlas','Laurent.order_complete','Laurent.column_support','reduce_complete','Free.reduce_cost','Free.trial_sound','Free.reduce_sound','Free.components','FreeGame.oneGameC','directC','direct','staged']
links={s:names[P+s] for s in track if P+s in names}
meta={'roots':links,'pmods':roots,'pending':missing,'proj':sum(r[7] for r in rows),'foreign':sum(not r[7] for r in rows),'count':len(files),'decls':len(rows),'when':datetime.datetime.fromtimestamp((T/'roots.json').stat().st_mtime).strftime('%d %b %Y · %H:%M'),'toolchain':'Lean 4.30.0-rc2','mathlib':'2f9133abd9b05667d66a6f624311c5f5e6868ab7'}
tour={};case=''
for line in Path('landmarks.txt').read_text().splitlines():
 if line.startswith('% '):case=line[2:];continue
 if not line:continue
 n,t,info=line.split('|',2); k=names.get('QuiverMutation.'+n)
 if k is not None:tour[k]=[t,info,case]
 else:raise ValueError('missing landmark: '+n)
meta['tour']=tour
meta['labels']={i:rows[i][0].removeprefix('QuiverMutation.') for q in paper.values() for i in q['formal']}
# File metadata and a per-module export, preserving the full text even for nondeclaration commands.
def text(o):return json.dumps(o,separators=(',',':'),ensure_ascii=False).replace('<','\\u003c').replace('>','\\u003e')
def enc(o):return base64.b64encode(gzip.compress(o.encode(),compresslevel=6,mtime=0)).decode()
def dataurl(path):return 'url(data:font/woff2;base64,'+base64.b64encode(path.read_bytes()).decode()+') format("woff2")'
css=(K/'dist/katex.min.css').read_text()
css=re.sub(r'src:url\((fonts/[^)]+.woff2)\)[^}]+',lambda m:'src:'+dataurl(K/'dist'/m[1]),css)
assert 'url(fonts' not in css
rust=next(Path('/nix/store').glob('*-rustc-*-doc/share/doc/docs/html/static.files')) if not os.getenv('RUSTF') else Path(os.environ['RUSTF'])
def rf(pat):return next(rust.glob(pat))
for family,stem,weight in [('Source','SourceSerif4-Regular',400),('Source','SourceSerif4-Semibold',600),('Fira','FiraSans-Regular',400),('Fira','FiraSans-Medium',500),('Mono','SourceCodePro-Regular',400)]:
 css+='@font-face{font-family:'+family+';src:'+dataurl(rf(stem+'-*.woff2'))+';font-weight:'+str(weight)+';font-display:swap}'
licenses=(K/'LICENSE').read_text()+'\n'+'\n'.join(rf(stem+'-LICENSE-*').read_text() for stem in ['SourceSerif4','FiraSans','SourceCodePro'])
# browser loads Lean data lazily. The paper atlas does not depend on decompression support.
raw=json.dumps([d,list(index),source],ensure_ascii=False,separators=(',',':'))
blob=enc(raw)
site=Path('shell.html').read_text().replace('/*STYLE*/',css+'\n'+Path('style.css').read_text()).replace('/*KATEX*/',(K/'dist/katex.min.js').read_text()).replace('/*DATA*/',f'const paper={text(paper)}, snap={text(meta)}, glossary={text(glossary)};').replace('/*BUNDLE*/',blob).replace('/*NOTICES*/',html.escape(licenses)).replace('/*APP*/',Path('app.js').read_text())
# Compact old-index bridge for notes saved from the first edition.
prev=Path('../proof-map/index.html')
if prev.exists():
 old=prev.read_text().split('id="leandata">',1)[1].split('</script>')[0]
 bridge=[names.get(row[0],-1) for row in json.loads(gzip.decompress(base64.b64decode(old)))[0]]
else:bridge=[]
site=site.replace('const v1Index=V1MAPPING;','const v1Index='+text(bridge)+';')
Path('index.html').write_text(site)
print('Paper',len(paper),'proj',meta['proj'],'foreign',meta['foreign'],'files',len(files),'entry points',list(links),'MiB',round(len(site)/2**20,2))
