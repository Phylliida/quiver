"""Build the V3 supplement in an isolated overlay and extract the complete formal graph.
Run in the pinned Lean environment with a library tree whose standard Plane modules are built.
This does not write to the Lean project or to older editions of the atlas.
"""
from pathlib import Path
import sys,os,subprocess,shutil,json,argparse
p=argparse.ArgumentParser();p.add_argument('--lib',required=True);p.add_argument('--work',required=True);p.add_argument('--previous',help='optional previous uncompressed capture for a checked incremental rebuild');a=p.parse_args()
L=Path(a.lib).resolve();T=Path(a.work).resolve();X=Path(__file__).resolve().parent
frozen=set((X/'roots-v2.txt').read_text().splitlines())
src=L/'QuiverMutation'; obj=L/'.lake/build/lib/lean/QuiverMutation'
assert (obj/'Plane/Free/Polynomial.olean').is_file()
T.mkdir(exist_ok=True,parents=True);m=T/'overlay'; out=m/'.lake/build/lib/lean';out.mkdir(parents=True,exist_ok=True)
for old,new in ((src,m/'QuiverMutation'),(obj,out/'QuiverMutation')):
 (new/'Plane').mkdir(parents=True,exist_ok=True)
 for f in list(old.iterdir())+list((old/'Plane').iterdir()):
  r=f.relative_to(old)
  if r.as_posix()=='Plane' or r.as_posix().startswith('Plane/V3.'):continue
  dest=new/r
  if f.is_dir() and old==src:
   # Don't rely on Path.rglob following directory symlinks for the sources.
   for g in f.rglob('*.lean'):
    if g.relative_to(old).parts[0]=='Plane' and '.'.join(g.relative_to(L).with_suffix('').parts) not in frozen:continue
    d=new/g.relative_to(old);d.parent.mkdir(parents=True,exist_ok=True)
    if not d.exists():d.symlink_to(g)
  elif not dest.exists():
   if old==src and r.parts[0]=='Plane' and '.'.join(f.relative_to(L).with_suffix('').parts) not in frozen:continue
   dest.symlink_to(f)
mod='QuiverMutation/Plane/V3';name=mod+'.lean'
shutil.copyfile(X/'Lean'/name,m/name)
env={**os.environ,'LEAN_PATH':str(out)+':'+os.environ['LEAN_PATH']}
subprocess.run(['lean','-DautoImplicit=false','-o',str(out/(mod+'.olean')),name],cwd=m,check=True,env=env)
res=subprocess.run(['lean','-DautoImplicit=false',str(X/'Audit.lean')],cwd=m,env=env,text=True,capture_output=True,check=True)
print(res.stdout,flush=True);(T/'audit.txt').write_text(res.stdout)
assert 'sorryAx' not in res.stdout and 'Plane.V3.order_complete' in res.stdout
if a.previous:
 cmd=['refresh.py',m,Path(a.previous).resolve(),T]
else:
 cmd=['capture.py','--lib',m,'--work',T]
subprocess.run([sys.executable,*cmd],cwd=X,check=True,env=env)
roots,pending=json.loads((T/'roots.json').read_text());assert not pending and set(roots)==frozen|{'QuiverMutation.Plane.V3'}
