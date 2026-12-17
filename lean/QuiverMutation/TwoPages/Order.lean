import QuiverMutation.TwoPages.Sound
import QuiverMutation.TwoPages.Reader
import QuiverMutation.Plane.Bit.Selector

/-! ## One indefinite order

The adjugate is computed once. The driver first checks the characteristic
polynomial, simple root and sign criterion. Only then does it try the
`n+1` rows, stopping at the first success. There is no fallback algorithm. -/
namespace QuiverMutation.TwoPages
open Plane Plane.Bit Plane.Laurent Matrix Dyadic Costed Frames
variable {n m : ℕ} {B Q L : Mat n} {o : Equiv.Perm (Fin n)}

def scan {α : Type} (f : α → Costed Bool) : List α → Costed Bool
  | [] => pure false
  | i::is => do if ← f i then pure true else scan f is

lemma scan_true {α : Type} (f : α → Costed Bool) (l : List α) :
    (scan f l).val = true ↔ ∃ i ∈ l, (f i).val = true := by
  induction l with
  | nil => simp [scan]
  | cons i is ih =>
    rw [scan,val_bind]
    cases h : (f i).val <;> simp [ih,h]

lemma scan_cost {α : Type} {f : α → Costed Bool} {C : ℕ} (h : ∀ i, (f i).cost ≤ C) (l : List α) :
    (scan f l).cost ≤ l.length*C := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons i is ih =>
    rw [scan,cost_bind,List.length_cons,Nat.succ_mul,add_comm (is.length*C)]
    apply Nat.add_le_add (h i); split
    · exact Nat.zero_le _
    · exact ih

def trialC (U : Mat n) (β : ℕ) (a : Fin n) (d : Data n) (z : SignType) (j : Fin (n+1)) :
    Costed Bool := do
  let s := β.size
  tick (scratch n s)
  let out ← recover (scratch n s) U (reader s d a z j) β
  pure (match out with
    | some V => isConnectedB (V+Vᵀ)
    | none => false)

def examine (U : Mat n) (β : ℕ) (a : Fin n) (f : Poly) (d : Data n) : Costed Bool := do
  let s := β.size
  tick (block n s)
  let root ← rootC (W n s) (SelC.aS n s) d
  let deriv ← testP s d (derivL d.f)
  let signs ← batch fun i => testP s d (d.K i a)
  if matchesP f d.f && root && (deriv != 0) && E2E.A.lamTest U signs then
    scan (trialC U β a d (signs a)) (List.finRange (n+1))
  else pure false

def orderC (B : Mat n) (o : Equiv.Perm (Fin n)) (a : Fin n) (f : Poly) : Costed Bool := do
  let U := table (companionAt B o)
  let d ← build (block n (maxAbs B).size) U
  examine U (maxAbs B) a f d

def accepted (U : Mat n) (β : ℕ) (a : Fin n) (f : Poly) : Prop :=
  matchesP f (charL U) = true ∧ rootCert U = true ∧ sgnR U (derivL (charL U)) ≠ 0 ∧
  E2E.A.lamTest U (anchorSigns U a) = true ∧
  ∃ j : Fin (n+1), ∃ V : Mat n,
    (recover (scratch n β.size) U (device U β.size a j) β).val = some V ∧ isConnectedB (V+Vᵀ) = true

lemma trial_true (U : Mat n) (β : ℕ) (a : Fin n) (j : Fin (n+1)) :
    (trialC U β a (data U) (anchorSigns U a a) j).val = true ↔
    ∃ V : Mat n, (recover (scratch n β.size) U (device U β.size a j) β).val = some V ∧
    isConnectedB (V+Vᵀ) = true := by
  simp only [trialC,device,anchorSigns,val_bind,val_pure]
  split <;> rename_i e <;> simp [e]

lemma order_true (B : Mat n) (o : Equiv.Perm (Fin n)) (a : Fin n) (f : Poly) :
    (orderC B o a f).val = true ↔ accepted (companionAt B o) (maxAbs B) a f := by
  simp only [orderC,table_eq,val_bind,build_val,examine,root_eq,cert_val,testP_val,batch_val]
  let U := companionAt B o
  let gate := matchesP f (charL U) && rootCert U && (sgnR U (derivL (charL U)) != 0) &&
    E2E.A.lamTest U (anchorSigns U a)
  change (if gate then scan (trialC U (maxAbs B) a (data U) (anchorSigns U a a))
    (List.finRange (n+1)) else pure false : Costed Bool).val = true ↔ accepted U _ a f
  rw [show ∀ x : Costed Bool, (if gate then x else pure false : Costed Bool).val = true ↔
    gate = true ∧ x.val = true from fun x => by cases gate <;> simp]
  simp only [gate,accepted,Bool.and_eq_true,bne_iff_ne,scan_true,List.mem_finRange,true_and,trial_true,and_assoc]

/-- No truth assumption on the proposed cyclic order or the roots used by
its sign queries. Successful reductions first give a genuine root frame;
only then are the spectral sign tests interpreted. -/
theorem order_sound (hb : IsSkew B) {a : Fin n} {f : Poly}
    (ok : (orderC B o a f).val = true) : MutationAcyclic B := by
  obtain ⟨-,hr,-,hl,j,V,e,h⟩ := (order_true ..).mp ok
  have ht : IsUnitri (companionAt B o) := companion_isUnitri _
  obtain ⟨hu,hob,M,hgram,roots⟩ := recover_sound ht e
  let Q := quiverOfGram V
  have hs : IsSkew Q := quiverOfGram_isSkew _
  have hup : UpperLabelled Q := quiverOfGram_upper hob
  have hg : Mᵀ * companion Q * M = companionAt B o := by
    unfold Q;rw [companion_quiverOfGram' hu];exact hgram
  have hroots : ∀ i, IsRealRoot (cartan Q) (M *ᵥ simple i) := by
    unfold Q;rw [cartan_quiverOfGram hu hob];exact roots
  have hc : IsConnected Q := isConnected_of_sym hu h
  obtain ⟨t,ht1,htr⟩ := rootCert_sound hr
  have hw := isWild_of_root (det_isUnit_of_gram (companion_isUnitri Q) ht hg)
    (coxP hs hup hg ht) ht1 htr
  obtain ⟨sd⟩ := spectralData_nonempty hs hup hc hw
  obtain ⟨c,nz,sg⟩ := anchor_spec ⟨hs,hup,hc,hw⟩ sd ht hg hroots a
  obtain ⟨g,pm,st⟩ := sign_back nz (fun i => ellP_ne_zero_of_realRoot_cls hs hup hc hw sd (hroots i)) sg hl
  exact two_test_mutationAcyclic hs hup hc hw sd hb ⟨hg,hroots⟩ pm st

theorem order_passes {B Q L : Mat (m+1)} {o : Equiv.Perm (Fin (m+1))}
    (hb : IsSkew B) (conn : IsConnected B) (hq : Base Q) {sd : SpectralData Q}
    (p : Passing B Q sd o L) (a : Fin (m+1)) : (orderC B o a (Laurent.char B)).val = true := by
  have ht : IsUnitri (companionAt B o) := companion_isUnitri _
  obtain ⟨c,nz,sg⟩ := anchor_spec hq sd ht p.tr.1 p.tr.2.1 a
  have hl := lamTest_of nz (fun i => ellP_ne_zero_of_realRoot_cls hq.sk hq.up hq.co hq.wi sd (p.tr.2.1 i)) sg p.st
  apply (order_true ..).mpr
  refine ⟨?_,rootCert_pos hq.sk hq.up sd p.tr.1 ht,?_,hl,?_⟩
  · apply matches_of;rw [characteristic hb conn p.compat,charL,realPoly_berk]
  · rw [sgnR_eq hq.sk hq.up sd p.tr.1 ht,←eval_realPoly,realPoly_derivL]
    exact sign_ne_zero.mpr (deriv_ne hq.sk hq.up sd p.tr.1 ht)
  · obtain ⟨j,⟨g⟩⟩ := good_trial hq sd p.tr a
    let β := maxAbs B
    let U := companionAt B o
    let q := device U β.size a j
    have ready := device_ready hq sd p.tr.1 ht g
    obtain ⟨V,hv,hc⟩ := strict_reduce ht g ready.ex (by
      rw [DecideW.transpose_sub_companionAt hb];exact isConnected_relabel conn o)
    exact ⟨j,V,((recover_sim (scratch (m+1) β.size) U q β).up ⟨_,ready⟩ V hv).1,hc⟩
end QuiverMutation.TwoPages
