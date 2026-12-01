import QuiverMutation.Collatz.Map
import QuiverMutation.Collatz.Base
import QuiverMutation.WordProblem.Tower

/-!
# The Collatz group as a tower of HNN extensions (Collatz group theorem)

Milestone C2 of the Collatz formalization (`docs/collatz/journal.md`); the one-dimensional analogue of
`WordProblem/AanderaaCohen.lean`.

Two HNN data over `B = F(a, b)` (Mathlib convention `L · h · L⁻¹ = φ h`):
* `t` (letter `0`): `θ 1 0 g ↦ θ 2 0 g`, i.e. `t a t⁻¹ = a²`, `t b t⁻¹ = b`, so `t b_n t⁻¹ = b_{2n}`;
* `s` (letter `1`): `θ 6 4 g ↦ θ 2 1 g`, i.e. `s a⁶ s⁻¹ = a²`, `s b_4 s⁻¹ = b_1`, so
  `s b_{6k+4} s⁻¹ = b_{2k+1}`.

`collatzTower` is the tower of the two extensions, `tGen = ⟨b_1, t, s⟩`, and `CG` is the HNN extension of
`collatzTower` along the identity of `tGen` (stable letter `c`).

Main result **`collatz_ac_main`**: for every integer `n`, `c` commutes with `b_n` in `CG` iff `n` lies in
the undirected component `compOne` of `1` under `2k ↔ k`, `2k+1 ↔ 6k+4`; and
**`collatz_group_iff`**: for `n : ℕ`, iff the Collatz orbit of `n` reaches `1`.
-/

namespace Collatz

open WordProblem

/-! ### HNN data from pairs of affine maps -/

/-- The HNN datum `θ M₁ c₁ g ↦ θ M₂ c₂ g` (from `θ M₁ c₁ (B)` to `θ M₂ c₂ (B)`). -/
noncomputable def datum (M₁ c₁ M₂ c₂ : ℤ) (h₁ : M₁ ≠ 0) (h₂ : M₂ ≠ 0) : HNNData B :=
  ⟨(θ M₁ c₁).range, (θ M₂ c₂).range,
    (MonoidHom.ofInjective (θ_injective c₁ h₁)).symm.trans
      (MonoidHom.ofInjective (θ_injective c₂ h₂))⟩

theorem datum_φ {M₁ c₁ M₂ c₂ : ℤ} (h₁ : M₁ ≠ 0) (h₂ : M₂ ≠ 0) (g : B)
    (h : θ M₁ c₁ g ∈ (datum M₁ c₁ M₂ c₂ h₁ h₂).H) :
    ((datum M₁ c₁ M₂ c₂ h₁ h₂).φ ⟨θ M₁ c₁ g, h⟩ : B) = θ M₂ c₂ g := by
  have e : (⟨θ M₁ c₁ g, h⟩ : (datum M₁ c₁ M₂ c₂ h₁ h₂).H) =
      MonoidHom.ofInjective (θ_injective c₁ h₁) g :=
    Subtype.ext (MonoidHom.ofInjective_apply _).symm
  rw [e]
  show ((MonoidHom.ofInjective (θ_injective c₂ h₂))
    ((MonoidHom.ofInjective (θ_injective c₁ h₁)).symm
      (MonoidHom.ofInjective (θ_injective c₁ h₁) g)) : B) = _
  rw [MulEquiv.symm_apply_apply, MonoidHom.ofInjective_apply]

/-- The datum of `t`: `t a t⁻¹ = a²`, `t b t⁻¹ = b`. -/
noncomputable def tDatum : HNNData B := datum 1 0 2 0 one_ne_zero two_ne_zero

/-- The datum of `s`: `s a⁶ s⁻¹ = a²`, `s b_4 s⁻¹ = b_1`. -/
noncomputable def sDatum : HNNData B := datum 6 4 2 1 (by norm_num) two_ne_zero

/-- The data of the tower: letter `0` is `t`, letter `1` is `s`. -/
noncomputable def collatzData : List (HNNData B) := [tDatum, sDatum]

/-- The tower `⟨a, b, t, s | t a t⁻¹ = a², t b t⁻¹ = b, s a⁶ s⁻¹ = a², s b_4 s⁻¹ = b_1⟩`. -/
noncomputable def collatzTower : Tower B := tower B collatzData

/-- The stable letter `t`. -/
noncomputable def tL : collatzTower.P := collatzTower.letter 0
/-- The stable letter `s`. -/
noncomputable def sL : collatzTower.P := collatzTower.letter 1

/-- The relation of a letter in terms of the affine maps. -/
theorem tower_datum_rel (i : ℕ) (hi : i < collatzData.length) {M₁ c₁ M₂ c₂ : ℤ} (h₁ : M₁ ≠ 0)
    (h₂ : M₂ ≠ 0) (hd : collatzData[i] = datum M₁ c₁ M₂ c₂ h₁ h₂) (g : B) :
    collatzTower.letter i * collatzTower.emb (θ M₁ c₁ g) =
      collatzTower.emb (θ M₂ c₂ g) * collatzTower.letter i := by
  have key : ∀ (d : HNNData B), collatzData[i] = d → ∀ h : d.H,
      collatzTower.letter i * collatzTower.emb h = collatzTower.emb (d.φ h) * collatzTower.letter i := by
    intro d hd' h
    subst hd'
    exact tower_letter_rel collatzData i hi h
  have := key _ hd ⟨θ M₁ c₁ g, ⟨g, rfl⟩⟩
  rwa [datum_φ] at this

/-- `t · θ₁₀ g · t⁻¹ = θ₂₀ g`. -/
theorem tL_rel (g : B) : tL * collatzTower.emb (θ 1 0 g) = collatzTower.emb (θ 2 0 g) * tL :=
  tower_datum_rel 0 (by decide) one_ne_zero two_ne_zero rfl g

/-- `s · θ₆₄ g · s⁻¹ = θ₂₁ g`. -/
theorem sL_rel (g : B) : sL * collatzTower.emb (θ 6 4 g) = collatzTower.emb (θ 2 1 g) * sL :=
  tower_datum_rel 1 (by decide) (by norm_num) two_ne_zero rfl g

/-- `t b_n t⁻¹ = b_{2n}`. -/
theorem tL_bb (n : ℤ) : tL * collatzTower.emb (bb n) = collatzTower.emb (bb (2 * n)) * tL := by
  have := tL_rel (bb n)
  rwa [θ_bb, θ_bb, one_mul, add_zero, add_zero] at this

/-- `s b_{6k+4} s⁻¹ = b_{2k+1}`. -/
theorem sL_bb (k : ℤ) :
    sL * collatzTower.emb (bb (6 * k + 4)) = collatzTower.emb (bb (2 * k + 1)) * sL := by
  have := sL_rel (bb k)
  rwa [θ_bb, θ_bb] at this

/-! ### The subgroup `⟨b_1, t, s⟩` -/

/-- `tGen = ⟨b_1, t, s⟩`. -/
noncomputable def tGen : Subgroup collatzTower.P :=
  Subgroup.closure ({collatzTower.emb (bb 1)} ∪ {x | x ∈ collatzTower.letters})

/-- The Collatz group `G_C`: the HNN extension of the tower centralizing `tGen` (stable letter `c`). -/
abbrev CG := HNNExtension collatzTower.P tGen tGen (MulEquiv.refl _)

theorem collatzTower_letters : collatzTower.letters.length = 2 := by
  rw [collatzTower, tower_letters_length]; rfl

theorem tL_mem : tL ∈ tGen :=
  Subgroup.subset_closure (Or.inr (Tower.letter_mem _ (by rw [collatzTower_letters]; decide)))

theorem sL_mem : sL ∈ tGen :=
  Subgroup.subset_closure (Or.inr (Tower.letter_mem _ (by rw [collatzTower_letters]; decide)))

theorem bb1_mem : collatzTower.emb (bb 1) ∈ tGen := Subgroup.subset_closure (Or.inl rfl)

/-- If `L ∈ H` and `L y = z L`, then `y ∈ H ↔ z ∈ H`. -/
theorem mem_iff_of_conj {P : Type*} [Group P] {H : Subgroup P} {L y z : P} (hL : L ∈ H)
    (h : L * y = z * L) : y ∈ H ↔ z ∈ H := by
  have hz : z = L * y * L⁻¹ := by rw [h, mul_inv_cancel_right]
  rw [hz, Subgroup.mul_mem_cancel_right H (inv_mem hL), Subgroup.mul_mem_cancel_left H hL]

/-- Membership of `b_m` in `tGen` is invariant under the Collatz steps. -/
theorem bb_mem_tGen_iff_of_step {m n : ℤ} (h : CStep m n) :
    collatzTower.emb (bb m) ∈ tGen ↔ collatzTower.emb (bb n) ∈ tGen := by
  rcases h with rfl | ⟨k, rfl, rfl⟩
  · exact (mem_iff_of_conj tL_mem (tL_bb n)).symm
  · exact (mem_iff_of_conj sL_mem (sL_bb k)).symm

/-- **Lemma 7** (the forward construction of certificates): `n ∈ A → b_n ∈ ⟨b_1, t, s⟩`. -/
theorem bb_mem_tGen_of_mem {n : ℤ} (hn : n ∈ compOne) : collatzTower.emb (bb n) ∈ tGen := by
  have key : ∀ x y : ℤ, Relation.EqvGen CStep x y →
      (collatzTower.emb (bb x) ∈ tGen ↔ collatzTower.emb (bb y) ∈ tGen) := by
    intro x y hxy
    induction hxy with
    | rel x y h => exact bb_mem_tGen_iff_of_step h
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (key n 1 hn).2 bb1_mem

/-- `tGen ≤ ⟨emb T_A, letters⟩`. -/
theorem tGen_le : tGen ≤ collatzTower.closure (TS compOne) := by
  rw [tGen, Subgroup.closure_le]
  rintro x (hx | hx)
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    exact Subgroup.subset_closure (Or.inl ⟨bb 1, (bb_mem_TS _ 1).2 one_mem_compOne, rfl⟩)
  · exact Subgroup.subset_closure (Or.inr hx)

/-- Goodness of `T_S` for a datum whose affine maps have the same preimage of `S`. -/
theorem datum_good (S : Set ℤ) {M₁ c₁ M₂ c₂ : ℤ} (h₁ : M₁ ≠ 0) (h₂ : M₂ ≠ 0)
    (hpre : aff M₁ c₁ ⁻¹' S = aff M₂ c₂ ⁻¹' S) :
    ∀ h : (datum M₁ c₁ M₂ c₂ h₁ h₂).H,
      (h : B) ∈ TS S ↔ ((datum M₁ c₁ M₂ c₂ h₁ h₂).φ h : B) ∈ TS S := by
  rintro ⟨_, g, rfl⟩
  rw [datum_φ]
  exact θ_mem_TS_iff_of_preimage S h₁ h₂ hpre g

/-- `T_A` is good for the datum of `t` (`n ∈ A ↔ 2n ∈ A`). -/
theorem tDatum_good : ∀ h : tDatum.H, (h : B) ∈ TS compOne ↔ (tDatum.φ h : B) ∈ TS compOne := by
  refine datum_good _ one_ne_zero two_ne_zero ?_
  ext n
  simp only [Set.mem_preimage, aff, one_mul, add_zero]
  exact (two_mul_mem_compOne n).symm

/-- `T_A` is good for the datum of `s` (`6n+4 ∈ A ↔ 2n+1 ∈ A`). -/
theorem sDatum_good : ∀ h : sDatum.H, (h : B) ∈ TS compOne ↔ (sDatum.φ h : B) ∈ TS compOne := by
  refine datum_good _ (by norm_num) two_ne_zero ?_
  ext n
  simp only [Set.mem_preimage, aff]
  exact (odd_mem_compOne n).symm

theorem collatzData_good :
    ∀ d ∈ collatzData, ∀ h : d.H, (h : B) ∈ TS compOne ↔ (d.φ h : B) ∈ TS compOne := by
  intro d hd
  simp only [collatzData, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact tDatum_good
  · exact sDatum_good

/-- `⟨b_1, t, s⟩ ∩ B = T_A`, on the basis elements: `b_n ∈ ⟨b_1, t, s⟩ ↔ n ∈ A`. -/
theorem bb_mem_tGen_iff (n : ℤ) : collatzTower.emb (bb n) ∈ tGen ↔ n ∈ compOne := by
  constructor
  · intro h
    rw [← bb_mem_TS]
    exact (tower_good collatzData (TS compOne) collatzData_good (bb n)).1 (tGen_le h)
  · exact bb_mem_tGen_of_mem

/-- The element `b_n` of `G_C`. -/
noncomputable def bG (n : ℤ) : CG := HNNExtension.of (collatzTower.emb (bb n))

/-- **Collatz group theorem (integer form).** In `G_C`, `c` commutes with `b_n` iff `n` lies in the
undirected component of `1` under `2k ↔ k`, `2k+1 ↔ 6k+4`. -/
theorem collatz_ac_main (n : ℤ) :
    (HNNExtension.t : CG) * bG n = bG n * HNNExtension.t ↔ n ∈ compOne := by
  rw [bG, t_comm_iff]
  exact bb_mem_tGen_iff n

/-- **Collatz group theorem.** For every natural number `n`, `[c, b_n] = 1` in `G_C` iff the Collatz
orbit of `n` reaches `1`. -/
theorem collatz_group_iff (n : ℕ) :
    (HNNExtension.t : CG) * bG n = bG n * HNNExtension.t ↔ ∃ k, collatz^[k] n = 1 := by
  rw [collatz_ac_main, natCast_mem_compOne_iff]

end Collatz

/-
Axiom check (`lean/scratch-CZ/Axioms1.lean`, 2026-11-30): `collatz_ac_main`, `collatz_group_iff` depend on
[propext, Classical.choice, Quot.sound].
-/
