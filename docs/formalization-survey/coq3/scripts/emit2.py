# Emit layered Lean certificate files for E_k^(1,1) total properness.
# usage: emit2.py NAME DATA.json OUTDIR CHUNK
import sys, json, os
name, datafile, outdir, S = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
data=json.load(open(datafile))
N=len(data); n=len(data[0]['C']); x=name.lower()
chunks=[list(range(i,min(i+S,N))) for i in range(0,N,S)]
os.makedirs(outdir,exist_ok=True)
mod=f"QuiverMutation.COQ3.Ell.{name}"
def vec(xs): return "![" + ", ".join(str(v) for v in xs) + "]"
def mat(M): return "!![" + "; ".join(", ".join(str(v) for v in row) for row in M) + "]"
def vv(L): return "![" + ", ".join(vec(v) for v in L) + "]"
hdr="namespace QuiverMutation.COQ3\n\nopen QuiverMutation QuiverMutation.COQ\n"
for j,ch in enumerate(chunks):
    L=[f"import QuiverMutation.COQ3.EllCert\n", f"/-! Certificate data, type `{name}^(1,1)`, representatives {ch[0]}–{ch[-1]} (generated). -/\n", hdr]
    for r in ch:
        e=data[r]
        L.append(f"def {x}C_{r} : Mat {n} := {mat(e['C'])}")
        L.append(f"def {x}K_{r} : Fin {n} → ℕ := {vec(e['key'])}")
        L.append(f"def {x}P_{r} : Fin {n} → Fin {n} → ℕ := {vv(e['pkey'])}")
        L.append(f"def {x}G_{r} : Fin {n} → Fin {n} → ℤ := {vv(e['g1'])}")
        L.append(f"def {x}T_{r} : Fin {n} → Fin {N} := {vec(e['t'])}")
        L.append(f"def {x}Q_{r} : Fin {n} → Fin {n} → Fin {n} := {vv(e['pi'])}")
        L.append(f"def {x}H_{r} : Fin {n} → Fin {n} → ℤ := {vv(e['g2'])}")
    L.append("\nend QuiverMutation.COQ3\n")
    open(f"{outdir}/{name}D{j}.lean","w").write("\n".join(L))
def tree(idx, f):
    if len(idx)==1: return f"(BT.leaf {f(idx[0])})"
    return f"(BT.node {tree(idx[0::2],f)} {tree(idx[1::2],f)})"
idx=list(range(N))
L=[ "\n".join(f"import {mod}D{j}" for j in range(len(chunks)))+"\n", f"/-! Lookup trees for the `{name}^(1,1)` certificate (generated). -/\n", hdr, "set_option maxRecDepth 100000\n"]
for fld,ty in [('C',f'Mat {n}'),('K',f'Fin {n} → ℕ'),('P',f'Fin {n} → Fin {n} → ℕ'),('G',f'Fin {n} → Fin {n} → ℤ'),('T',f'Fin {n} → Fin {N}'),('Q',f'Fin {n} → Fin {n} → Fin {n}'),('H',f'Fin {n} → Fin {n} → ℤ')]:
    L.append(f"noncomputable def {x}tree{fld} : BT ({ty}) := {tree(idx, lambda r: f'{x}{fld}_{r}')}")
L.append(f"\nnoncomputable def {x}cert : Cert {n} (Fin {N}) where\n  C r := {x}treeC.get r.val\n  key r := {x}treeK.get r.val\n  pkey r := {x}treeP.get r.val\n  g1 r := {x}treeG.get r.val\n  t r := {x}treeT.get r.val\n  πf r := {x}treeQ.get r.val\n  g2 r := {x}treeH.get r.val\n")
L.append("end QuiverMutation.COQ3\n")
open(f"{outdir}/{name}T.lean","w").write("\n".join(L))
for j,ch in enumerate(chunks):
    L=[f"import {mod}T\n", f"/-! Certificate checks, type `{name}^(1,1)`, representatives {ch[0]}–{ch[-1]} (generated). -/\n", hdr]
    for r in ch:
        e=data[r]
        L.append(f"def {x}Ct_{r} : Fin {n} → Mat {n} := ![" + ", ".join(f"{x}C_{t}" for t in e['t']) + "]")
        L.append(f"def {x}Kt_{r} : Fin {n} → Fin {n} → ℕ := ![" + ", ".join(f"{x}K_{t}" for t in e['t']) + "]")
        L.append(f"theorem {x}ok_{r} : CheckData {x}C_{r} {x}K_{r} {x}P_{r} {x}G_{r} {x}Ct_{r} {x}Kt_{r} {x}Q_{r} {x}H_{r} := by\n  decide +kernel")
        L.append(f"theorem {x}ca_{r} : {x}cert.CheckAt ⟨{r}, by decide⟩ :=\n  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl {x}ok_{r}")
    lo,hi=ch[0],ch[-1]+1
    L.append(f"\ntheorem {x}chunk{j} : ∀ (i : ℕ) (h : i < {N}), {lo} ≤ i → i < {hi} → {x}cert.CheckAt ⟨i, h⟩ := by\n  intro i h h1 h2\n  interval_cases i\n  exacts [" + ", ".join(f"{x}ca_{r}" for r in ch) + "]\n")
    L.append("end QuiverMutation.COQ3\n")
    open(f"{outdir}/{name}P{j}.lean","w").write("\n".join(L))
# top file
L=["\n".join(f"import {mod}P{j}" for j in range(len(chunks)))+"\n", f"/-! All checks of the `{name}^(1,1)` certificate (generated). -/\n", hdr, "set_option maxRecDepth 100000\n"]
body="  intro ⟨i, h⟩\n"
for j,ch in enumerate(chunks):
    lo,hi=ch[0],ch[-1]+1
    body+=f"  {'if' if j==0 else 'else if'} h{j} : i < {hi} then exact {x}chunk{j} i h (by omega) h{j}\n"
body+="  else omega\n"
L.append(f"theorem {x}check : ∀ r, {x}cert.CheckAt r := by\n{body}")
L.append("end QuiverMutation.COQ3\n")
open(f"{outdir}/{name}All.lean","w").write("\n".join(L))
print('chunks',len(chunks))
