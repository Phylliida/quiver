"""Fast incremental capture for changed Plane modules only; run capture.py for a clean build."""
from pathlib import Path
import os,sys,subprocess,json,shutil
L=Path(sys.argv[1]).resolve();old=Path(sys.argv[2]).resolve();T=Path(sys.argv[3]).resolve();T.mkdir(exist_ok=True,parents=True)
oldmods=set((old/'mods.txt').read_text().splitlines());files=set((L/'QuiverMutation/Plane').rglob('*.lean'));mods=[];new=[];pending=[]
for f in sorted(files):
 r=f.relative_to(L); o=L/'.lake/build/lib/lean'/r.with_suffix('.olean');m='.'.join(r.with_suffix('').parts)
 if os.getenv("QAOVERLAY") and (Path(os.getenv("QAOVERLAY"))/r.with_suffix(".olean")).exists(): o=Path(os.getenv("QAOVERLAY"))/r.with_suffix(".olean")
 if o.exists() and o.stat().st_mtime+1>=f.stat().st_mtime:
  mods.append(m)
  if m not in oldmods or (old/'src'/r).read_bytes()!=f.read_bytes():new.append(m)
 else:pending.append(str(r))
for r in list((L/'QuiverMutation').rglob('*.lean')):
 dest=T/'src'/r.relative_to(L);dest.parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(r,dest)
print('updated:',new,'pending:',pending,flush=True)
(T/'roots.json').write_text(json.dumps([mods,pending]));e=Path('extract.lean').read_text().replace('      for c in d.constants do','      if !('+json.dumps(new)+' : List String).contains m.toString then continue\n      for c in d.constants do');(T/'Snapshot.lean').write_text(''.join(f'import {m}\n' for m in mods)+e)
subprocess.run(['lean','-DautoImplicit=false',str(T/'Snapshot.lean')],cwd=L,check=True,env={**os.environ,'SNAPDIR':str(T)})
allmods=set((T/'mods.txt').read_text().splitlines());assert allmods-oldmods<=set(new),allmods-oldmods-set(new)
for m in (allmods & oldmods)-set(new):
 r=m.replace('.','/')+'.lean';assert (old/'src'/r).read_bytes()==(T/'src'/r).read_bytes(),r
rows={}
for line in (old/'decls.jsonl').open():
 a=json.loads(line)
 if not a[7] or (a[1] in allmods and a[1] not in new):rows[a[0]]=a
for line in (T/'decls.jsonl').open():
 a=json.loads(line);rows[a[0]]=a
used={v for a in rows.values() if a[7] for v in a[4]};assert not used-rows.keys(),used-rows.keys()
with (T/'decls.jsonl').open('w') as f:
 for a in rows.values():
  if a[7] or a[0] in used:print(json.dumps(a,ensure_ascii=False),file=f)
print('complete')
