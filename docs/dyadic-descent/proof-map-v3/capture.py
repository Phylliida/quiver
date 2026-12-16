"""Run in the pinned Lean environment with --lib path/to/lean and --work temporary directory."""
import argparse,shutil,os,sys,pathlib,json,hashlib,re,subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--lib',type=Path,required=True);p.add_argument('--work',type=Path,required=True);p.add_argument('--extra',nargs='*',default=[]);a=p.parse_args()
L=a.lib.resolve(); T=a.work.resolve(); T.mkdir(exist_ok=True,parents=True);here=Path(__file__).resolve().parent
def copy(x):
 dest=T/'src'/x.relative_to(L);dest.parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(x,dest)
roots=[p for p in sorted((L/'QuiverMutation/Plane').rglob('*.lean'))]; ok=[]; missing=[]
for x in roots:
 obj=L/'.lake/build/lib/lean'/x.relative_to(L).with_suffix('.olean')
 if obj.exists() and x.stat().st_mtime<=obj.stat().st_mtime+1:ok.append('.'.join(x.relative_to(L).with_suffix('').parts))
 else:missing.append(str(x.relative_to(L)))
for x in (L/'QuiverMutation').rglob('*.lean'):copy(x)
print(len(ok),'entries; not built at capture:',missing,flush=True)
(T/'roots.json').write_text(json.dumps([ok,missing]));(T/'Snapshot.lean').write_text(''.join(f'import {x}\n' for x in ok+a.extra)+(here/'extract.lean').read_text())
subprocess.run(['lean','-DautoImplicit=false',str(T/'Snapshot.lean')],cwd=L,check=True,env={**os.environ,'SNAPDIR':str(T)})
