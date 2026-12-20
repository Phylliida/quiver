import QuiverMutation.TLP.Projection

/-!
# Totally linearly proper orders: index of headline theorems

Sources: [NT] Neville–Thomas, *A skew-symmetrizable extension of the theory of cyclically ordered
quivers* (manuscript, `spth.tex`), Def 1.9, 1.15, Prop 1.18, Def 1.19, 1.23, Prop 1.27;
[P10] `docs/prover-prompts-2026-12-19/P10-TLP-ORDERS.md`, `P10-PROOF.md`, `P10-RESULTS.md`
(items 3, 5, 10).

**M1 (`TLP/Defs.lean`)**: `LWEquiv`, `cutDeg`, `PlusAt`, `MinusAt`, `LinProper`, `mutPlus`,
`mutMinus`, `LStep`, `LRun`, `TLP`, `TLPOnline`; `lwEquiv_iff_cutDeg`, `exists_order_of_cutDeg`,
`isProperAt_iff_plusAt_or_minusAt`, `mutPlus_lwEquiv`, `mutMinus_lwEquiv`, `tlp_congr`,
`TLPOnline.tlp`.

**M2 (`TLP/Cyclic.lean`)**: `tlp_cyclic_totallyProper`, `nt_prop_1_27`, `tlp_inLambda`.

**M3 (`TLP/L2.lean`)**: `one_le_wsum_wval` (winding inequality), `extRel_acyclic`,
`linProper_iff_not_cut_cut`, `exists_order_of_prescribed`, `tlp_L2`, `tlp_L2_mutationAcyclic`.

**M4 (`TLP/Polytope.lean`)**: `hasDeg_mutPlus`, `hasDeg_mutMinus` (one-move rules), `run_iff_sol`,
`tlp_iff_sol_height`, `exists_order_of_height`, `tlp_inf`, `tlp_sup`, `elimK_iff`,
`sol_iff_satAll`, `tlp_diff_bounds`, `tlp_iff_test_words`.

**M5 (`TLP/Projection.lean`)**: `inSet_newD_iff`, `closed_newD`, `upd_spec`, `runAlg_spec`,
`stall_iff_cut_cut`, `runAlg_bounds`, `Describes.same_classes`, `tlp_iff_no_stall`,
`tlp_iff_totallyProper_and_no_stall`.
-/

namespace QuiverMutation.TLP

open QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-- M1: TLP depends only on the linear wiggle class. -/
example {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)} (h : LWEquiv B o o') :
    TLP B o ↔ TLP B o' := tlp_congr hB h

/-- M1: online TLP implies TLP. -/
example {B : Mat n} {o : Equiv.Perm (Fin n)} (h : TLPOnline B o) : TLP B o := h.tlp

/-- M2: the cyclic closure of a TLP order is totally proper ([NT, Prop 1.27]). -/
example {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} (h : TLP B o) :
    TotallyProper B o := tlp_cyclic_totallyProper hB h

/-- M3: Theorem L2. -/
example {B : Mat n} (hB : IsSkew B) (hMA : MutationAcyclic B) {o : Equiv.Perm (Fin n)}
    (h : TLP B o) :
    ∃ σ, TotallyProper B σ ∧
      ∃ o', LWEquiv B o o' ∧ (∀ k, IsProperAt B o' k) ∧ WEquiv B o' σ :=
  tlp_L2_mutationAcyclic hB hMA h

/-- M4: the TLP classes are a difference polytope in the heights. -/
example {B : Mat n} (hB : IsSkew B) {o₀ : Equiv.Perm (Fin n)} (h0 : TLP B o₀) :
    ∃ D : Fin n → Fin n → WithTop ℤ, ∀ (o : Equiv.Perm (Fin n)) (p : Fin n → ℤ),
      IsHeight B o₀ o p → (TLP B o ↔ ∀ i j, ((p i - p j : ℤ) : WithTop ℤ) ≤ D i j) :=
  tlp_diff_bounds hB h0

/-- M4: closure under pointwise minimum of heights. -/
example {B : Mat n} (hB : IsSkew B) {o₀ o₁ o₂ : Equiv.Perm (Fin n)} (h0 : TotallyProper B o₀)
    {p₁ p₂ : Fin n → ℤ} (hp₁ : IsHeight B o₀ o₁ p₁) (hp₂ : IsHeight B o₀ o₂ p₂)
    (h₁ : TLP B o₁) (h₂ : TLP B o₂) : ∃ o, IsHeight B o₀ o (p₁ ⊓ p₂) ∧ TLP B o :=
  tlp_inf hB h0 hp₁ hp₂ h₁ h₂

/-- M5: TLP ⇔ the forward update never stalls and the endpoint test passes. -/
example {B : Mat n} (hB : IsSkew B) (hC : IsConnected B) (o : Equiv.Perm (Fin n)) :
    TLP B o ↔ TotallyProper B o ∧
      ∀ ks, ∃ st, runAlg B (cutDeg o, 0) ks = some st ∧ EndTest (mutateSeq ks B) st :=
  tlp_iff_totallyProper_and_no_stall hB hC o

end QuiverMutation.TLP
