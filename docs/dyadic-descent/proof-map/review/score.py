"""Assemble a scored, reproducible review of the frozen atlas. No machine-generated marks."""
from pathlib import Path
import csv,json,os,sys,hashlib,re
here=Path(__file__).resolve().parent
os.chdir(here)
w=Path(sys.argv[1]) if len(sys.argv)>1 else here.parents[4]/'writing'
base=Path('baseline')
rubs=json.loads((w/'rubrics/rubrics.json').read_text())
marks={}; gates={}
for l in Path('marks.txt').read_text().splitlines():
 if l.startswith('#') or not l:continue
 if l.startswith('['):r=l[1:-1];continue
 x,s,e=l.split(' ',2);k=r+'-'+x;assert k not in marks and s in ('-','0','1','2','3') and e;marks[k]=[int(s) if s!='-' else 'N/A',e]
for l in Path('gates.txt').read_text().splitlines():
 k,t,e=l.split(' ',2);assert k not in gates and t in ('pass','-','trigger') and e;gates[k]=[t if t!='-' else 'N/A',e]
ss=[];gs=[];tot=[];sections=[];scores={}
def pct(items):
 pairs=[(c['weight'],marks[c['id']][0]) for c in items if marks[c['id']][0]!='N/A'];a=sum(x*y for x,y in pairs);b=sum(x*3 for x,y in pairs);return len(pairs),a,b,100*a/b if b else None
def fmt(u):return 'N/A' if u is None else f'{u:.1f}'
for r in rubs:
 rid=r['id'];cap=100;sec={};cs=[]
 for g in r['gates']:
  k=rid+'-'+g['id']; t,e=gates[k];gs.append([k,g['title'],t,g['cap'],e]);
  if t=='trigger':cap=min(cap,g['cap'])
 for s in r['sections']:
  for c in s['criteria']:
   k=c['id'];v,e=marks[k];ss.append([k,s['title'],c['title'],c['weight'],v,e]);cs.append(c)
  a,b,c,d=pct(s['criteria']);sec[s['id']]=fmt(d);sections.append([rid,s['id'],s['title'],a,b,c,fmt(d)])
 a,b,c,d=pct(cs);scores[rid]=min(d,cap) if d!=None else None;tot.append([r['title'],a,len(cs)-a,b,c,fmt(d),fmt(scores[rid]),' · '.join(k+' '+v for k,v in sec.items())]);
assert {s[0]for s in ss}==marks.keys() and {s[0]for s in gs}==gates.keys()
assert len(ss)==252 and len(gs)==21 and len(rubs)==10
def write(f,head,rows):
 with open(f+'.csv','w',newline='')as fp:
  w=csv.writer(fp);w.writerow(head.split('|'));w.writerows(rows)
write('scores','ID|Section|Criterion|Weight|Score|Review evidence',ss);write('gates','ID|Gate|Verdict|Cap if triggered|Evidence',gs);write('sections','Rubric|Section|Topic|Scored|Points|Maximum|Percent',sections)
raw=json.loads((base/'routes.json').read_text());vs=raw['variants'];assert len({s[0] for s in vs})==672
cards={}
for i,l in enumerate((base/'paper.txt').read_text().splitlines(),1):
 if l.startswith(('% ',)):group=l[2:];continue
 if l.startswith(('#','@')):
  k,t=l[1:].split('|')[:2];cards[k]=[i,group,t]
notes={}
for l in Path('cards.txt').read_text().splitlines():
 k,c,m=l.split(' ',2);assert k not in notes and c in marks;notes[k]=[c,m]
assert cards.keys()==notes.keys() and len(cards)==126
entries=[];default=next(xs for a,xs,_ in vs if a==raw['base']);
for k,(i,group,t) in cards.items():
 paths=[a for a,xs,_ in vs if k in xs];entries.append([k,i,t,group,default.index(k)+1 if k in default else '-',len(paths),*notes[k]])
write('cards','Card|Line in baseline/paper.txt|Title|Section|Default position|Plans containing card|Criterion|Observation or change',entries)
comp=[('Research mix',.4*scores['R1']+.4*scores['R2']+.2*scores['R3']),('Expository mix',.5*scores['R4']+.3*scores['R2']+.2*scores['R3'])]
rows=['# Score sheet · before the structural revision','','[Reader tests and conclusions](REPORT.md) · [252 rows of evidence](scores.csv) · [Gate log](gates.csv) · [Per-entry notes](cards.csv) · [Sections](sections.csv)','', 'For the frozen [paper layer](baseline/paper.txt), not a grade of the subsequent changes. One grade per applicable criterion, not one vote per export. Points = sum of weight × score. Maximum = 3 × sum of applicable weights. One decimal shown. No cap applied.','', '|Rubric|Scored|N/A|Weighted points|Score / 100|Sections|','|---|---:|---:|---:|---:|---|']
for name,a,z,b,c,d,e,sec in tot:rows.append(f'|{name}|{a}|{z}|{str(b)+"/"+str(c) if c else "—"}|**{e}**|{sec}|')
rows+=['',*(f'- **{key}: {fmt(v)}**' for key,v in comp),'','The R1–R4 mixes use unrounded scores. R6–R10 are independent diagnostics. No lecture was given, so R5 has no denominator.','','## Gate decisions','','|Gate|Verdict|If triggered|Reason|','|---|---|---:|---|']
for k,name,t,c,e in gs:rows.append(f'|{k} {name}|{t}|{c}|{e}|')
rows+=['','## Individual marks','', 'Source IDs are stable across the revision. Line numbers refer to [baseline/paper.txt](baseline/paper.txt), `g:` to [glossary.txt](baseline/glossary.txt) and `l:` to [landmarks.txt](baseline/landmarks.txt).']
for r in rubs:
 rows+=['',f'### {r["title"]}','','|ID|Criterion|Weight|0–3|Evidence|','|---|---|---:|---:|---|']
 for k,_,t,wgt,v,e in ss:
  if k.split('-')[0]==r['id']:rows.append('|'+ '|'.join(str(s).replace('|','\\|') for s in (k,t,wgt,v,e))+'|')
Path('SCORES.md').write_text('\n'.join(rows)+'\n');print(*rows[8:18],sep='\n');print('composites',comp)
