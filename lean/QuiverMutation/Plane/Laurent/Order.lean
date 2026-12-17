import QuiverMutation.Plane.Laurent.Switch
import QuiverMutation.Plane.Complete

/-! A single Kahn extension: recover vertex order directly, with the
edge test on the switched Gram matrix. No `selectD` or `windingOrder`. -/
namespace QuiverMutation.Plane.Laurent
open Matrix Dyadic
variable {m : ℕ} {B Q L : Mat (m+1)} {o σ : Equiv.Perm (Fin (m+1))}

def extend (B : Mat (m+1)) (s : Fin (m+1) → SignType) : Option (Equiv.Perm (Fin (m+1))) :=
  match kahnK (precedes B s) (m+1) Finset.univ 0 (fun _ => 0) with
  | none => none
  | some key => some (Sel.sortBy fun v => (key v : ℤ))

def orderP (B : Mat (m+1)) (r : Fin (m+1)) : Option (Equiv.Perm (Fin (m+1))) :=
  let s := switches B r
  if ∃ x, s x = 0 then none else extend B s

lemma extension (hb : IsSkew B) {s : Fin (m+1) → SignType}
    (e : ∀ i j, precedes B s i j ↔ B i j ≠ 0 ∧ opos o i < opos o j) :
    ∃ σ, extend B s = some σ ∧ SameOr B o σ := by
  have h := kahnK_some (precedes B s) (o := o) (fun i j h => ((e i j).mp h).2)
    (m+1) Finset.univ 0 (fun _ => 0) (by simp)
  obtain ⟨key,hk⟩ := Option.isSome_iff_exists.mp h
  have inv : KInv (precedes B s) Finset.univ 0 (fun _ => 0) :=
    ⟨by simp,by simp,by simp⟩
  have last : ∃ t, KInv (precedes B s) ∅ t key := by
    rcases kahnK_inv _ _ _ _ _ _ inv hk with h0|h1;exact ⟨0,h0⟩;exact h1
  obtain ⟨_,_,_,hedge⟩ := last
  let σ := Sel.sortBy fun v => (key v:ℤ)
  have dir (i j) (nz : B i j ≠ 0) (lt : opos o i < opos o j) : opos σ i < opos σ j := by
    have h := (hedge i j ((e _ _).mpr ⟨nz,lt⟩) (Finset.notMem_empty j)).2
    exact Sel.opos_sortBy_lt (by exact_mod_cast h)
  refine ⟨σ,by simp [extend,hk,σ],fun i j nz => ⟨dir i j nz,?_⟩⟩
  intro lt
  have ne : opos o i ≠ opos o j := fun h => ne_of_joined hb nz (o.symm.injective (Fin.ext h))
  exact lt_of_not_ge fun ge => lt_asymm lt (dir j i (by rw [hb];omega) (lt_of_le_of_ne ge ne.symm))

lemma same_passing (hb : IsSkew B) {sd : SpectralData Q} (p : Passing B Q sd o L) (same : SameOr B o σ) :
    ∃ M, Passing B Q sd σ M := by
  let M := L * colMat fun a => simple (relOrd o σ a)
  have tt : IsTransport Q (companionAt B σ) M := isTransport_sameOr same p.tr
  refine ⟨M,inLambda_sameOr hb same p.compat,tt,?_⟩
  have h (a) : M *ᵥ simple a = L *ᵥ simple (relOrd o σ a) := by
    unfold M;rw [←mulVec_mulVec,colMat_mulVec_simple]
  simp only [h];exact stOk_sameOr same p.st

theorem order_of_passing (hb : IsSkew B) (conn : IsConnected B) (hq : Base Q) {sd : SpectralData Q}
    (p : Passing B Q sd o L) (r : Fin (m+1)) :
    ∃ σ, orderP B r = some σ ∧ SameOr B o σ ∧ ∃ M, Passing B Q sd σ M := by
  have hn : ¬∃ i, switches B r i = 0 := fun ⟨i,h⟩ =>
    column_support hb conn p.compat hq.sk hq.up hq.co hq.wi sd p.tr r i h
  obtain ⟨σ,h,e⟩ := extension hb (precedes_iff hb conn hq p r)
  exact ⟨σ,by simp only [orderP,if_neg hn];exact h,e,same_passing hb p e⟩

theorem order_complete (hb : IsSkew B) (conn : IsConnected B) (hq : Base Q) (sd : SpectralData Q)
    {ks : List (Fin (m+1))} {π : Equiv.Perm (Fin (m+1))} (hmut : mutateSeq ks Q = relabel π B)
    (r : Fin (m+1)) : ∃ σ, orderP B r = some σ ∧ ∃ M, Passing B Q sd σ M := by
  obtain ⟨o,L,ho,tr,_,st⟩ := select_exists_lambda_cls hq.sk hq.up hq.co hq.wi sd r hmut
  obtain ⟨σ,h,_,p⟩ := order_of_passing hb conn hq (show Passing B Q sd o L from ⟨ho,tr,st⟩) r
  exact ⟨σ,h,p⟩
end QuiverMutation.Plane.Laurent
