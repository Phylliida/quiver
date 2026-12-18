import QuiverMutation.Plane.Free.Reduce
import QuiverMutation.Plane.Bit.Trial

/-! # Exact projection trial

Use the certified, sign-changing interval as the starting point of every
query. The tables and interval are shared. `Meter` fields affect charges
only; no branch (including doubling) consults the meter. -/
namespace QuiverMutation.Plane.Free
open Matrix Bit Laurent Dyadic Costed Frames
variable {n : ℕ} {U B : Mat n}

structure Meter where
  block : ℕ
  span : ℕ
  radius : ℕ

structure Pack (U : Mat n) where
  d : Data n
  dep : ℕ
  p : ℚ × ℚ
  eq : d = data U
  depth : dep = kRho U
  ends_eq : p = ends U

/-- The characteristic polynomial and adjugate are computed once, then
one bracket is copied to the sign evaluator. -/
def prepare (m : Meter) (U : Mat n) : Costed (Pack U) :=
  let b := build m.block U
  let d := b.val
  let k := ratSteps n (derivL d.f) d.S
  let D := exactBlock n m.span m.radius k
  let pair := bisC D (Exact.rootTest d.f n 1) 0 d.S k
  let p := pair.val
  have eq : d = data U := build_val m.block U
  have dep : k = kRho U := by rw [steps_eq];unfold k;rw [eq];rfl
  have ep : (p.1-(p.2-p.1),p.2) = ends U := by
    unfold p pair;rw [bis_val,dep,eq];rfl
  ⟨⟨d,k,(p.1-(p.2-p.1),p.2),eq,dep,ep⟩,b.cost + (D + pair.cost + D)⟩

def Pack.certify (p : Pack U) : Bool :=
  let f := p.d.f.map (Int.cast : ℤ → ℚ)
  decide (1 ≤ p.p.1) && decide (p.p.1 ≤ p.p.2) && decide (LP.eval p.p.1 f < 0) && decide (0 < LP.eval p.p.2 f)

lemma Pack.pass (p : Pack U) : p.certify = rootCert U := by
  unfold certify;rw [p.ends_eq,p.eq];rfl

def Pack.signer (p : Pack U) (m : Meter) : Signer :=
  signC n m.span m.radius p.d.S p.dep p.p p.d.f

lemma Pack.plain (p : Pack U) (m : Meter) : Free.plain (p.signer m) = signU U := by
  funext G;unfold Free.plain signer;rw [signC_val,p.ends_eq,p.eq];rfl

/-- One set of charged checks, keeping the computed data for the descent. -/
structure Start (U : Mat n) (a : Fin n) (m : Meter) where
  s : Signer
  d : Forms n
  eq : Free.plain s = signU U
  frm : d = actual U a
  pass : rootCert U = true
  signs : E2E.A.lamTest U (fun i => signU U (kernelPoly U i a)) = true
  link : ∃ p : Pack U, s = p.signer m

def gate (m : Meter) (p : Pack U) (a : Fin n) (f : Poly) : Costed (Option (Start U a m)) :=
  let s := p.signer m
  let t := s (derivL p.d.f)
  let sg := batch fun i => s (p.d.K i a)
  let cost := m.block + t.cost + sg.cost
  if h : matchesP f p.d.f ∧ p.certify ∧ t.val ≠ 0 ∧ E2E.A.lamTest U sg.val then
    let d : Forms n := ⟨fun i => p.d.K i a,fun i => LP.scale (if sg.val a = -1 then -1 else 1) (p.d.K a i),
      LP.scale (if sg.val a = -1 then -1 else 1) (p.d.K a a)⟩
    have seen : sg.val = (fun i => signU U (kernelPoly U i a)) := by
      unfold sg;rw [batch_val,p.eq];exact funext fun i => congrFun (p.plain m) _
    have ef : d = actual U a := by unfold d;rw [seen,p.eq];rfl
    ⟨some ⟨s,d,p.plain m,ef,p.pass ▸ h.2.1,seen ▸ h.2.2.2,p,rfl⟩,cost⟩
  else ⟨none,cost⟩

variable {a : Fin n} {m : Meter} {r : ℝ}

lemma Start.nz (z : Start U a m) (hr : Root U r) : 0 < LP.eval r z.d.q := by
  rw [z.frm,hr.anchor,abs_pos]
  have hl := z.signs
  simp only [E2E.A.lamTest,Bool.and_eq_true,decide_eq_true_eq] at hl
  have h := hl.1 a
  rw [hr.exact,eval_kernelPoly] at h; exact sign_ne_zero.mp h

def Start.device (z : Start U a m) : Device n :=
  ⟨askC z.d z.s,verifyC z.d z.s,by
    obtain ⟨r,h⟩ := root_exists z.pass
    exact ⟨_,z.d.ask_spec (s:=Free.plain z.s) (r:=r) (by rw [z.eq];exact h.exact)⟩⟩

lemma Start.model (z : Start U a m) (hr : Root U r) :
    Model z.device (z.d.row r) (Projected.scale r (mu n r (LP.eval r z.d.q))) := by
  have ex : ∀ G, Free.plain z.s G = SignType.sign (LP.eval r G) := by rw [z.eq];exact hr.exact
  exact projection_model hr.one_lt (z.nz hr) z.d (z.d.ask_spec ex) (z.d.correct ex hr.one_lt (z.nz hr))

lemma Start.admitted (z : Start U a m) : ∃ φ δ, Model z.device φ δ := by
  obtain ⟨r,hr⟩ := root_exists z.pass
  exact ⟨_,_,z.model hr⟩

def Start.run (z : Start U a m) (ht : IsUnitri U) : Costed Bool := do
  let out ← Free.reduceC z.device m.block U ht z.admitted
  pure (match out with
    | none => false
    | some V => isConnectedB (V+Vᵀ))

/-- The tests used by the solver are signs at the *signed* bracket root.
After reconstructing any frame they coincide with the original tests. -/
lemma sign_agree {Q L : Mat n} (hs : IsSkew Q) (hu : UpperLabelled Q) (sd : SpectralData Q)
    (hg : Lᵀ * companion Q * L = U) (ht : IsUnitri U) : signU U = sgnR U := by
  funext G; rw [(transported_root hs hu sd hg ht).exact,sgnR_eq hs hu sd hg ht]

theorem Start.sound {o : Equiv.Perm (Fin n)} (z : Start (companionAt B o) a m)
    (hb : IsSkew B) (ht : IsUnitri (companionAt B o)) (h : (z.run ht).val = true) : MutationAcyclic B := by
  simp only [run,val_bind,val_pure] at h
  split at h
  · cases h
  · rename_i V hv
    obtain ⟨hu,hob,M,hgram,roots⟩ := Free.reduce_sound ht z.admitted hv
    let Q := quiverOfGram V
    have hs : IsSkew Q := quiverOfGram_isSkew _
    have hup : UpperLabelled Q := quiverOfGram_upper hob
    have hg : Mᵀ * companion Q * M = companionAt B o := by
      unfold Q; rw [companion_quiverOfGram' hu];exact hgram
    have hroots : ∀ i, IsRealRoot (cartan Q) (M *ᵥ simple i) := by
      unfold Q;rw [cartan_quiverOfGram hu hob];exact roots
    have hc : IsConnected Q := isConnected_of_sym hu h
    obtain ⟨t,ht1,htr⟩ := rootCert_sound z.pass
    have hw := isWild_of_root (det_isUnit_of_gram (companion_isUnitri Q) ht hg)
      (coxP hs hup hg ht) ht1 htr
    obtain ⟨sd⟩ := spectralData_nonempty hs hup hc hw
    obtain ⟨c,nz,sg⟩ := anchor_spec ⟨hs,hup,hc,hw⟩ sd ht hg hroots a
    have hl := z.signs
    rw [sign_agree hs hup sd hg ht] at hl
    obtain ⟨g,pm,st⟩ := sign_back nz (fun i => ellP_ne_zero_of_realRoot_cls hs hup hc hw sd (hroots i)) sg hl
    exact two_test_mutationAcyclic hs hup hc hw sd hb ⟨hg,hroots⟩ pm st

def scan (m : Meter) (U : Mat n) (ht : IsUnitri U) (a : Fin n) (f : Poly) : Costed Bool := do
  let p ← prepare m U
  let t ← gate m p a f
  match t with
  | none => pure false
  | some z => z.run ht

def trial (m : Meter) (B : Mat n) (o : Equiv.Perm (Fin n)) (a : Fin n) (f : Poly) : Costed Bool :=
  scan m (table (companionAt B o)) (by rw [table_eq];exact companion_isUnitri _) a f

private lemma scan_congr (m : Meter) (a : Fin n) (f : Poly) {X Y : Mat n}
    (eq : X = Y) (hx : IsUnitri X) (hy : IsUnitri Y) : scan m X hx a f = scan m Y hy a f := by
  subst X;rfl

lemma trial_eq (m : Meter) (B : Mat n) (o : Equiv.Perm (Fin n)) (a : Fin n) (f : Poly) :
    Free.trial m B o a f = scan m (companionAt B o) (companion_isUnitri _) a f := by
  apply scan_congr m a f (table_eq (companionAt B o))

theorem trial_sound {o : Equiv.Perm (Fin n)} (hb : IsSkew B) {f : Poly}
    (h : (Free.trial m B o a f).val = true) : MutationAcyclic B := by
  rw [trial_eq,scan,val_bind,val_bind] at h;split at h
  · contradiction
  · exact Start.sound (o:=o) (a:=a) (m:=m) _ hb _ h
end QuiverMutation.Plane.Free
