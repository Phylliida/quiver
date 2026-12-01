import QuiverMutation.Tang.MembershipN

/-!
# The discrepancy invariant of reflection words (milestone D4, generic part)

`docs/collatz/DISTANCE-BLUEPRINT.md`, §2.1–2.2.

* Affine maps of `ℤ^K` as permutations of `K → ℤ`: `IsTr c x` (`x` is a translation by a vector with entries
  bounded by `c`), `IsAI y` (`y : z ↦ ε (z ∘ σ) + w`, `ε = ±1`), `CP y` (conjugation by `y` preserves `IsTr c`).
  `IsTr.mul`, `IsTr.inv`, `IsAI.mul`, `IsAI.cp`, `CP.mul`.
* Reflection words as pairs: `pairsOf TL l = ∏ (gᵢ, gᵢ⁻¹)` with swaps (`prod_refl_eq`, the recursion of
  `MembershipN.prod_mem_OmegaL` made explicit) and `pairsOf_eq_of_prod`: a word of reflections with product
  `Λ(w, 1)` has `pairsOf = (w, 1)` (faithfulness).
* **`refl_len_discrepancy`**: if `ψ : F(Gen k) → Perm(K → ℤ)` has involutive affine-isometric letters and
  `ψ(g)²` is a translation bounded by `C` for every normal `g`, then a word of `ℓ` reflections with product
  `Λ(w, 1)` makes `ψ(w)` a translation bounded by `C ℓ`.
-/

namespace Tang

open Matrix

/-! ### Affine maps of `ℤ^K` -/

section Aff

variable {K : Type*}

/-- `x` is a translation by a vector with entries bounded by `c`. -/
def IsTr (c : ℕ) (x : Equiv.Perm (K → ℤ)) : Prop :=
  ∃ w : K → ℤ, (∀ j, |w j| ≤ c) ∧ ∀ z, x z = z + w

/-- `y` is an affine isometry `z ↦ ε (z ∘ σ) + w` with `ε = ±1`. -/
def IsAI (y : Equiv.Perm (K → ℤ)) : Prop :=
  ∃ (σ : K → K) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ ∃ w : K → ℤ, ∀ z, y z = (fun j => ε * z (σ j)) + w

/-- Conjugation by `y` preserves bounded translations. -/
def CP (y : Equiv.Perm (K → ℤ)) : Prop := ∀ (c : ℕ) (x : Equiv.Perm (K → ℤ)), IsTr c x → IsTr c (y * x * y⁻¹)

theorem IsTr.one (c : ℕ) : IsTr c (1 : Equiv.Perm (K → ℤ)) :=
  ⟨0, fun j => by simp, fun z => by simp⟩

theorem IsTr.mono {c c' : ℕ} {x : Equiv.Perm (K → ℤ)} (h : IsTr c x) (hc : c ≤ c') : IsTr c' x := by
  obtain ⟨w, hw, hx⟩ := h
  exact ⟨w, fun j => (hw j).trans (by exact_mod_cast hc), hx⟩

theorem IsTr.mul {a b : ℕ} {x y : Equiv.Perm (K → ℤ)} (hx : IsTr a x) (hy : IsTr b y) : IsTr (a + b) (x * y) := by
  obtain ⟨w, hw, hx⟩ := hx
  obtain ⟨w', hw', hy⟩ := hy
  refine ⟨w' + w, fun j => ?_, fun z => ?_⟩
  · simp only [Pi.add_apply]
    have := abs_add_le (w' j) (w j)
    have := hw j; have := hw' j
    push_cast; linarith
  · rw [Equiv.Perm.mul_apply, hy, hx, add_assoc]

theorem IsTr.inv {c : ℕ} {x : Equiv.Perm (K → ℤ)} (hx : IsTr c x) : IsTr c x⁻¹ := by
  obtain ⟨w, hw, hx⟩ := hx
  refine ⟨-w, fun j => by simpa using hw j, fun z => ?_⟩
  have := hx (x⁻¹ z)
  rw [show x (x⁻¹ z) = z from Equiv.apply_symm_apply x z] at this
  funext j
  have h := congrFun this j
  simp only [Pi.add_apply] at h
  simp only [Pi.add_apply, Pi.neg_apply]
  linarith

theorem IsTr.apply_eq {c : ℕ} {v : K → ℤ} {x : Equiv.Perm (K → ℤ)} (hx : IsTr c x) (hv : ∀ z, x z = z + v)
    (j : K) : |v j| ≤ c := by
  obtain ⟨w, hw, hx'⟩ := hx
  have : v = w := by
    have h1 := hv 0
    have h2 := hx' 0
    rw [h1] at h2
    simpa using h2
  rw [this]; exact hw j

theorem IsAI.mul {y y' : Equiv.Perm (K → ℤ)} (hy : IsAI y) (hy' : IsAI y') : IsAI (y * y') := by
  obtain ⟨σ, ε, hε, w, hy⟩ := hy
  obtain ⟨σ', ε', hε', w', hy'⟩ := hy'
  refine ⟨σ' ∘ σ, ε * ε', ?_, fun j => ε * w' (σ j) + w j, fun z => ?_⟩
  · rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> simp
  · rw [Equiv.Perm.mul_apply, hy', hy]
    funext j
    simp only [Pi.add_apply, Function.comp_apply]
    ring

theorem IsAI.cp {y : Equiv.Perm (K → ℤ)} (hy : IsAI y) : CP y := by
  intro c x hx
  obtain ⟨σ, ε, hε, w, hy⟩ := hy
  obtain ⟨v, hv, hx⟩ := hx
  refine ⟨fun j => ε * v (σ j), fun j => ?_, fun z => ?_⟩
  · rcases hε with rfl | rfl <;> simpa using hv (σ j)
  · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hx, hy]
    have hz := hy (y⁻¹ z)
    rw [show y (y⁻¹ z) = z from Equiv.apply_symm_apply y z] at hz
    funext j
    have := congrFun hz j
    simp only [Pi.add_apply] at this ⊢
    linarith

theorem CP.mul {y y' : Equiv.Perm (K → ℤ)} (hy : CP y) (hy' : CP y') : CP (y * y') := by
  intro c x hx
  have := hy c _ (hy' c x hx)
  have e : y * y' * x * (y * y')⁻¹ = y * (y' * x * y'⁻¹) * y⁻¹ := by group
  rw [e]; exact this

theorem CP.one : CP (1 : Equiv.Perm (K → ℤ)) := fun c x hx => by simpa using hx

/-- If the letters act by involutive affine isometries, conjugation by any element preserves bounded
translations. -/
theorem cp_of_letters {k : ℕ} (ψ : FreeGroup (Gen k) →* Equiv.Perm (K → ℤ))
    (hAI : ∀ q, IsAI (ψ (FreeGroup.of q))) (hinv : ∀ q, ψ (FreeGroup.of q) * ψ (FreeGroup.of q) = 1)
    (g : FreeGroup (Gen k)) : CP (ψ g) := by
  induction g using FreeGroup.induction_on with
  | C1 => rw [map_one]; exact CP.one
  | of q => exact (hAI q).cp
  | inv_of q _ =>
    have e : ψ (FreeGroup.of q)⁻¹ = ψ (FreeGroup.of q) := by
      rw [map_inv]; exact inv_eq_of_mul_eq_one_right (hinv q)
    rw [e]; exact (hAI q).cp
  | mul x y hx hy => rw [map_mul]; exact hx.mul hy

end Aff

/-! ### Reflection words as pairs -/

namespace LetterRep

variable {k : ℕ} (ρ : LetterRep k) (TL : List (GWord k))

/-- The free-group element of the normal `i`. -/
def gw (i : Fin ([] :: TL).length) : FreeGroup (Gen k) := FreeGroup.mk (([] :: TL).get i)

/-- The pair of a word of reflections. -/
def pairsOf (l : List (Fin ([] :: TL).length)) : FreeGroup (Gen k) × FreeGroup (Gen k) :=
  l.foldr (fun i m => (gw TL i, (gw TL i)⁻¹) * m.swap) 1

theorem refl_vL_eq' (i : Fin ([] :: TL).length) :
    refl (ρ.vL ([] :: TL) i) = ρ.Lhat (gw TL i, (gw TL i)⁻¹) * Smat := by
  rw [Lhat_gen, vL, wmat_eq_phi]; rfl

theorem prod_refl_eq : ∀ l : List (Fin ([] :: TL).length),
    (l.map fun i => refl (ρ.vL ([] :: TL) i)).prod = ρ.Lhat (pairsOf TL l) ∨
      (l.map fun i => refl (ρ.vL ([] :: TL) i)).prod = ρ.Lhat (pairsOf TL l) * Smat
  | [] => Or.inl (by simp [pairsOf, Lhat_one])
  | i :: l => by
    have key : ∀ m, refl (ρ.vL ([] :: TL) i) * ρ.Lhat m =
        ρ.Lhat ((gw TL i, (gw TL i)⁻¹) * m.swap) * Smat := by
      intro m
      rw [refl_vL_eq', Lhat_mul, ← Smat_Lhat_Smat]
      simp only [mul_assoc, Smat_mul_self, mul_one]
    have hp : pairsOf TL (i :: l) = (gw TL i, (gw TL i)⁻¹) * (pairsOf TL l).swap := rfl
    rw [List.map_cons, List.prod_cons, hp]
    rcases prod_refl_eq l with h | h
    · right; rw [h, key]
    · left; rw [h, ← mul_assoc, key, mul_assoc, Smat_mul_self, mul_one]

/-- **Faithfulness**: a word of reflections with product `Λ(w, 1)` has pair `(w, 1)`. -/
theorem pairsOf_eq_of_prod (w : GWord k) (l : List (Fin ([] :: TL).length))
    (h : (l.map fun i => refl (ρ.vL ([] :: TL) i)).prod = Lam (ρ.wmat w) 1) :
    pairsOf TL l = (FreeGroup.mk w, 1) := by
  rw [wmat_eq_phi] at h
  set m := pairsOf TL l
  rcases prod_refl_eq ρ TL l with hA | hB
  · have hA' := h.symm.trans hA
    obtain ⟨h1, h2⟩ := faithful_A (Matrix.SpecialLinearGroup.det_coe _)
      (Matrix.SpecialLinearGroup.det_coe _)
      (CongruenceSubgroup.Gamma_mem.1 (ρ.phi_mem_gamma4 m.2)).2.2.2 (by rw [hA']; rfl)
    have hw : FreeGroup.mk w = m.1 := ρ.phi_injective (Matrix.SpecialLinearGroup.ext _ _ fun i j => by rw [h1])
    have hb : m.2 = 1 := ρ.phi_injective (Matrix.SpecialLinearGroup.ext _ _ fun i j => by
      rw [h2, map_one]; rfl)
    exact Prod.ext hw.symm hb
  · have hB' := h.symm.trans hB
    exact (faithful_B (Matrix.SpecialLinearGroup.det_coe _) (Matrix.SpecialLinearGroup.det_coe _)
      (by rw [hB']; rfl)).elim

variable {K : Type*}

/-- The discrepancy of the pair of a word of reflections. -/
theorem disc_pairsOf (ψ : FreeGroup (Gen k) →* Equiv.Perm (K → ℤ)) (hcp : ∀ g, CP (ψ g)) (C : ℕ)
    (hC : ∀ i, IsTr C (ψ (gw TL i) * ψ (gw TL i))) :
    ∀ l : List (Fin ([] :: TL).length),
      IsTr (C * l.length) (ψ (pairsOf TL l).1 * (ψ (pairsOf TL l).2)⁻¹)
  | [] => by simpa [pairsOf] using IsTr.one (K := K) 0
  | i :: l => by
    have ih := disc_pairsOf ψ hcp C hC l
    set A := (pairsOf TL l).1
    set B := (pairsOf TL l).2
    have hp : pairsOf TL (i :: l) = (gw TL i * B, (gw TL i)⁻¹ * A) := rfl
    rw [hp]
    have e : ψ (gw TL i * B) * (ψ ((gw TL i)⁻¹ * A))⁻¹ =
        (ψ (gw TL i) * (ψ A * (ψ B)⁻¹)⁻¹ * (ψ (gw TL i))⁻¹) * (ψ (gw TL i) * ψ (gw TL i)) := by
      simp only [map_mul, map_inv]
      group
    rw [e, List.length_cons, Nat.mul_succ]
    exact IsTr.mul (hcp _ _ _ ih.inv) (hC i)

/-- **The discrepancy bound.** -/
theorem refl_len_discrepancy (ψ : FreeGroup (Gen k) →* Equiv.Perm (K → ℤ))
    (hAI : ∀ q, IsAI (ψ (FreeGroup.of q))) (hinv : ∀ q, ψ (FreeGroup.of q) * ψ (FreeGroup.of q) = 1)
    (C : ℕ) (hC : ∀ i, IsTr C (ψ (gw TL i) * ψ (gw TL i))) (w : GWord k) (l : List (Fin ([] :: TL).length))
    (h : (l.map fun i => refl (ρ.vL ([] :: TL) i)).prod = Lam (ρ.wmat w) 1) :
    IsTr (C * l.length) (ψ (FreeGroup.mk w)) := by
  have hd := disc_pairsOf TL ψ (cp_of_letters ψ hAI hinv) C hC l
  rw [pairsOf_eq_of_prod ρ TL w l h] at hd
  simpa using hd

end LetterRep

end Tang
