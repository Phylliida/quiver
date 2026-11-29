import QuiverMutation.Affine.Correct
import QuiverMutation.AccelReduceProof

/-!
# The affine macro satisfies `AffSpec`

At the pairing matrix `A = cartan B`, for the reduction of `y` modulo `S` from a valid state `Γ₀` with `S`
pairwise nonpositive and `y ∉ S`:

* `frame_of_valid`, `psdSpan_of_psdOn`: the hypotheses of `affMacro_spec` from the call site;
* `reach_seq`: a legal play (`Reach`) from a valid state is a sequence of valid states as in `AffSpec`;
* **`affMacro_affSpec`**: `AffSpec S y Γ₀ (affMacro (cartan B) O S y)`.
-/

namespace QuiverMutation

namespace Affine

open Matrix Accel Kac

set_option linter.unusedSectionVars false

variable {n : ℕ} {B : Mat n} {φ : Fin n → ℝ} (O : Oracle φ)

lemma tpos_iff_raw {S : Finset (Fin n)} {y : Fin n} (Γ : St B φ) :
    TPos B φ S y Γ ↔ TPosR (cartan B) φ S y Γ.1 := Iff.rfl

/-- The frame of a valid state with `S` pairwise nonpositive. -/
lemma frame_of_valid (hB : IsSkew B) {S : Finset (Fin n)} {y : Fin n} (hyS : y ∉ S) (Γ : St B φ)
    (hS : ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil (cartan B) (Γ.1 σ) (Γ.1 τ) ≤ 0) :
    Frame (cartan B) φ S y Γ.1 :=
  ⟨hyS, fun _ _ _ _ => bil_comm (isCartanLike_cartan hB) _ _,
    fun σ _ => (Γ.2.pos σ).1.bil_self (isCartanLike_cartan hB), hS, fun σ _ => (Γ.2.pos σ).2⟩

/-- Positive semidefiniteness of the Gram matrix of `S` on `P` gives positive semidefiniteness on the span
of the vectors of `P`. -/
lemma psdSpan_of_psdOn {S P : Finset (Fin n)} (hPS : P ⊆ S) (Γ0 Γ : St B φ)
    (hsame : ∀ σ ∈ S, Γ.1 σ = Γ0.1 σ) (h : UGStrategy.PSDon (gram Γ0 S) (P.subtype (· ∈ S))) :
    PsdSpan (cartan B) Γ.1 P := by
  intro x hx
  set x' : S → ℤ := fun σ => x σ with hx'
  have hsupp : ∀ σ, σ ∉ P.subtype (· ∈ S) → x' σ = 0 := by
    intro σ hσ
    exact hx σ (fun h' => hσ (Finset.mem_subtype.2 h'))
  have hQ := h x' hsupp
  have hsum : ∀ f : Fin n → Vec n, (∀ i, i ∉ S → x i = 0) →
      ∑ σ : S, x' σ • f σ = ∑ i, x i • f i := by
    intro f hf
    rw [Finset.sum_coe_sort S (fun i => x i • f i)]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    rw [hf i hi, zero_smul]
  have hxS : ∀ i, i ∉ S → x i = 0 := fun i hi => hx i (fun h' => hi (hPS h'))
  have e : UGFinite.Q (gram Γ0 S) x' x' =
      bil (cartan B) (∑ i, x i • Γ.1 i) (∑ i, x i • Γ.1 i) := by
    have e1 : ∑ i, x i • Γ.1 i = ∑ σ : S, x' σ • Γ0.1 σ := by
      rw [← hsum Γ.1 hxS]
      exact Finset.sum_congr rfl fun σ _ => by rw [hsame σ σ.2]
    rw [e1, bil_sum_left']
    unfold UGFinite.Q Accel.gram
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [bil_sum_right', Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    ring
  rw [← e]; exact hQ
where
  bil_sum_left' {ι : Type} [Fintype ι] (v : ι → Vec n) (c : ι → ℤ) (w : Vec n) :
      bil (cartan B) (∑ a, c a • v a) w = ∑ a, c a * bil (cartan B) (v a) w := by
    simp only [bil, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  bil_sum_right' {ι : Type} [Fintype ι] (v : ι → Vec n) (c : ι → ℤ) (w : Vec n) :
      bil (cartan B) w (∑ a, c a • v a) = ∑ a, c a * bil (cartan B) w (v a) := by
    simp only [bil, mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- **Legal plays from a valid state are sequences of valid states.** -/
lemma reach_seq (hB : IsSkew B) (hgen : Generic B φ) {S P : Finset (Fin n)} {y : Fin n} (hPS : P ⊆ S)
    (hyS : y ∉ S) {Γ' : Fin n → Vec n} :
    ∀ (Γ : St B φ), Reach (cartan B) φ S y P Γ.1 Γ' →
      ∃ (L : ℕ) (G : ℕ → St B φ) (σs : ℕ → Fin n), G 0 = Γ ∧ (G L).1 = Γ' ∧
        ∀ t < L, ¬ TPos B φ S y (G t) ∧ σs t ∈ P ∧ 0 < posR (cartan B) (G t).1 y (σs t) ∧
          (G (t + 1)).1 = fireAt (cartan B) (G t).1 y (σs t) := by
  intro Γ h
  generalize hΓ : Γ.1 = Γ1 at h
  induction h generalizing Γ with
  | refl Γ2 =>
    exact ⟨0, fun _ => Γ, fun _ => y, rfl, hΓ, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | @step Γ2 Γ3 σ hT hσ hp _ ih =>
    subst hΓ
    have hσy : σ ≠ y := fun e => hyS (e ▸ hPS hσ)
    have hh : (bil (cartan B) (Γ.1 y) (Γ.1 σ) : ℝ) * ev φ (Γ.1 σ) < ev φ (Γ.1 y) := by
      by_contra hc; push Not at hc
      exact hT (Or.inr ⟨σ, hPS hσ, hp, hc⟩)
    let Γn : St B φ := ⟨fireAt (cartan B) Γ.1 y σ, fire_valid hB hgen Γ.2 hσy hp hh⟩
    obtain ⟨L, G, σs, hG0, hGL, hstep⟩ := ih Γn rfl
    refine ⟨L + 1, fun t => if t = 0 then Γ else G (t - 1), fun t => if t = 0 then σ else σs (t - 1),
      by simp, by simpa using hGL, fun t ht => ?_⟩
    rcases t with _ | t
    · simp only [if_true, show (0 + 1 : ℕ) ≠ 0 by omega, if_false, Nat.add_sub_cancel, hG0]
      exact ⟨hT, hσ, hp, rfl⟩
    · simp only [show t + 1 ≠ 0 by omega, show t + 1 + 1 ≠ 0 by omega, if_false, Nat.add_sub_cancel]
      exact hstep t (by omega)

/-- **The affine macro satisfies `AffSpec`.** For the reduction of `y ∉ S` modulo `S` from a valid state
`Γ₀` with `S` pairwise nonpositive, on every positive semidefinite `P ⊆ S`, `affMacro` returns the end state
of a legal play inside `P` that stops at its first T-position or when `P` is exhausted. -/
theorem affMacro_affSpec (hB : IsSkew B) (hgen : Generic B φ) {S : Finset (Fin n)} {y : Fin n}
    (Γ0 : St B φ) (hyS : y ∉ S)
    (hS : ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil (cartan B) (Γ0.1 σ) (Γ0.1 τ) ≤ 0) :
    AffSpec S y Γ0 (affMacro (cartan B) O S y) := by
  intro Γ P hPS hsame hpsd
  have hS' : ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil (cartan B) (Γ.1 σ) (Γ.1 τ) ≤ 0 := by
    intro σ hσ τ hτ hστ
    rw [hsame σ hσ, hsame τ hτ]; exact hS σ hσ τ hτ hστ
  have hF := frame_of_valid hB hyS Γ hS'
  have hspan := psdSpan_of_psdOn hPS Γ0 Γ hsame hpsd
  obtain ⟨hreach, hend⟩ := affMacro_spec (cartan B) O hPS hF hspan (Γ.2.pos y).2
  obtain ⟨L, G, σs, hG0, hGL, hstep⟩ := reach_seq hB hgen hPS hyS Γ hreach
  refine ⟨L, G, σs, hG0, hGL, hstep, ?_⟩
  rw [tpos_iff_raw, hGL]
  exact hend

end Affine

end QuiverMutation
