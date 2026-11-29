import QuiverMutation.Affine.Complete7
import QuiverMutation.Affine.Spec

/-!
# The fueled affine macro satisfies `AffSpec` below the height `h_min · 2^X`

`AffSpec` quantifies over every valid state `Γ` agreeing with `Γ₀` on `S`; the height of `Γ y` is then
unbounded, and a macro whose cost is bounded independently of the heights cannot finish every such play.
`AffSpecH S y Γ₀ H` is `AffSpec` restricted to the states with `ev φ (Γ y) ≤ H`.

* **`affMacroF_affSpecH`**: `AffSpecH S y Γ₀ (h_min · 2^X) (affMacroF (cartan B) O X S y)`;
* `affMacroF_affSpecH_le`: under `∀ i, ev φ (Γ₀ i) ≤ h_min · 2^X`, the fueled macro meets `AffSpec` on every
  state whose `y`-height is at most that of `Γ₀`;
* `ev_reach_le`: legal plays lower the height of `y`, so every state reached from `Γ₀` qualifies.
-/

namespace QuiverMutation

namespace Affine

open Matrix Accel Kac

set_option linter.unusedSectionVars false

variable {n : ℕ} {B : Mat n} {φ : Fin n → ℝ} (O : Oracle φ)

/-- `AffSpec` on the states whose `y`-height is at most `H`. -/
def AffSpecH (S : Finset (Fin n)) (y : Fin n) (Γ0 : St B φ) (H : ℝ)
    (affM : (Fin n → Vec n) → Finset (Fin n) → Costed (Fin n → Vec n)) : Prop :=
  ∀ (Γ : St B φ) (P : Finset (Fin n)), P ⊆ S → SameS (S := S) (Γ0 := Γ0) Γ →
    UGStrategy.PSDon (gram Γ0 S) (P.subtype (· ∈ S)) → ev φ (Γ.1 y) ≤ H →
    ∃ (L : ℕ) (G : ℕ → St B φ) (σs : ℕ → Fin n), G 0 = Γ ∧ (G L).1 = (affM Γ.1 P).val ∧
      (∀ t < L, ¬ TPos B φ S y (G t) ∧ σs t ∈ P ∧ 0 < posR (cartan B) (G t).1 y (σs t) ∧
        (G (t + 1)).1 = fireAt (cartan B) (G t).1 y (σs t)) ∧
      (TPos B φ S y (G L) ∨ ∀ σ ∈ P, posR (cartan B) (G L).1 y σ ≤ 0)

lemma AffSpecH.of_affSpec {S : Finset (Fin n)} {y : Fin n} {Γ0 : St B φ} {H : ℝ}
    {affM : (Fin n → Vec n) → Finset (Fin n) → Costed (Fin n → Vec n)} (h : AffSpec S y Γ0 affM) :
    AffSpecH S y Γ0 H affM :=
  fun Γ P hPS hsame hpsd _ => h Γ P hPS hsame hpsd

lemma AffSpecH.mono {S : Finset (Fin n)} {y : Fin n} {Γ0 : St B φ} {H H' : ℝ} (hHH : H' ≤ H)
    {affM : (Fin n → Vec n) → Finset (Fin n) → Costed (Fin n → Vec n)} (h : AffSpecH S y Γ0 H affM) :
    AffSpecH S y Γ0 H' affM :=
  fun Γ P hPS hsame hpsd hH => h Γ P hPS hsame hpsd (hH.trans hHH)

/-- **The fueled affine macro satisfies `AffSpec` below the height `h_min · 2^X`.** For the reduction of
`y ∉ S` modulo `S` from a valid state `Γ₀` with `S` pairwise nonpositive, on every positive semidefinite
`P ⊆ S` and every state with `ev φ (Γ y) ≤ h_min · 2^X`, `affMacroF` returns the end state of a legal play
inside `P` that stops at its first T-position or when `P` is exhausted. -/
theorem affMacroF_affSpecH (hB : IsSkew B) (hgen : Generic B φ) {S : Finset (Fin n)} {y : Fin n}
    (Γ0 : St B φ) (hyS : y ∉ S)
    (hS : ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil (cartan B) (Γ0.1 σ) (Γ0.1 τ) ≤ 0)
    {hmin : ℝ} (hm : 0 < hmin) (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β) (X : ℕ) :
    AffSpecH S y Γ0 (hmin * 2 ^ X) (affMacroF (cartan B) O S y X) := by
  intro Γ P hPS hsame hpsd hH
  have hS' : ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil (cartan B) (Γ.1 σ) (Γ.1 τ) ≤ 0 := by
    intro σ hσ τ hτ hστ
    rw [hsame σ hσ, hsame τ hτ]; exact hS σ hσ τ hτ hστ
  have hF := frame_of_valid hB hyS Γ hS'
  have hspan := psdSpan_of_psdOn hPS Γ0 Γ hsame hpsd
  obtain ⟨hreach, hend⟩ := affMacroF_spec (cartan B) O hPS hF hspan hm
    (fun σ _ => hmle _ (Γ.2.pos σ)) (Γ.2.pos y).2 hH
  obtain ⟨L, G, σs, hG0, hGL, hstep⟩ := reach_seq hB hgen hPS hyS Γ hreach
  refine ⟨L, G, σs, hG0, hGL, hstep, ?_⟩
  rw [tpos_iff_raw, hGL]
  exact hend

/-- **Corollary, in the form of the height hypothesis on `Γ₀`.** If every vector of `Γ₀` has height at most
`h_min · 2^X`, the fueled macro meets `AffSpec` on every state whose `y`-height is at most that of `Γ₀`. -/
theorem affMacroF_affSpecH_le (hB : IsSkew B) (hgen : Generic B φ) {S : Finset (Fin n)} {y : Fin n}
    (Γ0 : St B φ) (hyS : y ∉ S)
    (hS : ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil (cartan B) (Γ0.1 σ) (Γ0.1 τ) ≤ 0)
    {hmin : ℝ} (hm : 0 < hmin) (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β) {X : ℕ}
    (hX : ∀ i, ev φ (Γ0.1 i) ≤ hmin * 2 ^ X) :
    AffSpecH S y Γ0 (ev φ (Γ0.1 y)) (affMacroF (cartan B) O S y X) :=
  (affMacroF_affSpecH O hB hgen Γ0 hyS hS hm hmle X).mono (hX y)

/-- **Legal plays lower the height of `y`** (generic pairing matrix). -/
lemma ev_reach_le (A : Mat n) {S P : Finset (Fin n)} {y : Fin n} (hPS : P ⊆ S) {Γ Γ' : Fin n → Vec n}
    (h : Reach A φ S y P Γ Γ') (hF : Frame A φ S y Γ) : ev φ (Γ' y) ≤ ev φ (Γ y) := by
  induction h with
  | refl => exact le_rfl
  | @step Γ1 Γ2 σ _ hσ hp _ ih =>
    refine (ih (hF.fire A σ)).trans ?_
    rw [ev_fireAt (φ := φ) A Γ1 σ (y := y)]
    have hpos := hF.hpos σ (hPS hσ)
    have : (0 : ℝ) < posR A Γ1 y σ := by exact_mod_cast hp
    nlinarith

end Affine

end QuiverMutation
