import Mathlib
import QuiverMutation.Tang.RowOrbit

/-!
# The ping-pong embedding of the free group into `Γ(4)` (Track Q, milestone Q8, part 1)

Tang, *Undecidability of quiver mutation equivalence* (arXiv 2611.00158v2), §2 (the embedding of `F`
into the level-four congruence subgroup). See `docs/tang-undecidability/BLUEPRINT-Q.md`, §2.8.1.

* `Gen k`: the generators `x`, `t i`, `s i` (`a_i = t_i s_i`) and two paddings; `Gen.idx` assigns
  distinct positive integers (`x ↦ 1`, `pad e ↦ 2 + e`).
* `gmat j = U^j V U^{-j} = !![1 + 16j, −64j²; 4, 1 − 16j]`; `genSL`, `phi = FreeGroup.lift genSL`.
* `phi_injective`: `FreeGroup.injective_lift_of_ping_pong` for the action of `SL(2, ℤ)` on nonzero
  integer vectors, with ping-pong sets defined by integer inequalities in the coordinates
  `(v₀ − 4 j v₁, v₁)`, in which `gmat j` acts as `(p, w) ↦ (p, w + 4p)`.
* `phi_mem_gamma4`: the image lies in `Γ(4)`.

Note: with `open Matrix`, the names `SpecialLinearGroup.coe_*` resolve to the module-theoretic
`_root_.SpecialLinearGroup`; use `Matrix.SpecialLinearGroup.*` explicitly.
-/

namespace Tang

open Matrix

/-! ### Generators -/

/-- Generators of `F`: `x`, the involutions `t i`, `s i` (with `a_i = t_i s_i`), two paddings. -/
inductive Gen (k : ℕ)
  | x
  | t (i : Fin k)
  | s (i : Fin k)
  | pad (e : Fin 2)
  deriving DecidableEq, Fintype

instance (k : ℕ) : Nontrivial (Gen k) := ⟨⟨.x, .pad 0, fun h => by cases h⟩⟩

/-- The index `j` of the conjugate `U^j V U^{-j}` assigned to a generator. -/
def Gen.idx {k : ℕ} : Gen k → ℕ
  | .x => 1
  | .pad e => 2 + e
  | .t i => 4 + 2 * i
  | .s i => 5 + 2 * i

lemma Gen.idx_injective {k : ℕ} : Function.Injective (Gen.idx (k := k)) := by
  intro q q' h
  cases q <;> cases q' <;> simp only [Gen.idx] at h <;> first
    | rfl
    | omega
    | (congr 1; ext; omega)

lemma Gen.one_le_idx {k : ℕ} (q : Gen k) : 1 ≤ q.idx := by
  cases q <;> simp only [Gen.idx] <;> omega

/-- `U^j V U^{-j}` with `U = !![1,4;0,1]`, `V = !![1,0;4,1]`. -/
def gmat (j : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1 + 16 * j, -64 * j ^ 2; 4, 1 - 16 * j]

/-- The adjugate of a `2 × 2` matrix, written out (computable, fast). -/
def adj2 (a : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![a 1 1, -a 0 1; -a 1 0, a 0 0]

lemma adj2_eq_adjugate (a : Matrix (Fin 2) (Fin 2) ℤ) : adj2 a = a.adjugate := by
  rw [adjugate_fin_two]; rfl

lemma det_gmat (j : ℤ) : (gmat j).det = 1 := by
  rw [gmat, det_fin_two_of]; ring

/-- The generator matrices in `SL(2, ℤ)`. -/
def genSL {k : ℕ} (q : Gen k) : SpecialLinearGroup (Fin 2) ℤ := ⟨gmat q.idx, det_gmat _⟩

/-- The embedding `φ : F → SL(2, ℤ)`. -/
def phi (k : ℕ) : FreeGroup (Gen k) →* SpecialLinearGroup (Fin 2) ℤ := FreeGroup.lift genSL

/-! ### The action on nonzero integer vectors -/

/-- Nonzero integer vectors. -/
def NZ : Type := {v : Fin 2 → ℤ // v ≠ 0}

lemma mulVec_ne_zero (g : SpecialLinearGroup (Fin 2) ℤ) {v : Fin 2 → ℤ} (hv : v ≠ 0) :
    (g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v ≠ 0 := by
  intro h
  apply hv
  have hg : (g : Matrix (Fin 2) (Fin 2) ℤ).adjugate * (g : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
    rw [adjugate_mul]; simp
  have : (g : Matrix (Fin 2) (Fin 2) ℤ).adjugate *ᵥ ((g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) = v := by
    rw [mulVec_mulVec, hg, one_mulVec]
  rw [← this, h, mulVec_zero]

instance : MulAction (SpecialLinearGroup (Fin 2) ℤ) NZ where
  smul g v := ⟨(g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v.1, mulVec_ne_zero g v.2⟩
  one_smul v := Subtype.ext (by
    show ((1 : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v.1 = v.1
    simp)
  mul_smul g h v := Subtype.ext (by
    show ((g * h : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v.1 =
      (g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ((h : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v.1)
    rw [mulVec_mulVec]
    congr 1)

lemma NZ.smul_val (g : SpecialLinearGroup (Fin 2) ℤ) (v : NZ) :
    (g • v).1 = (g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v.1 := rfl

/-! ### Ping-pong sets -/

/-- The coordinate `p' = v₀ − 4 j v₁`. -/
def pc (j : ℤ) (v : Fin 2 → ℤ) : ℤ := v 0 - 4 * j * v 1

lemma pc_gmat (j : ℤ) (v : Fin 2 → ℤ) : pc j (gmat j *ᵥ v) = pc j v := by
  simp [pc, gmat, mulVec, dotProduct, Fin.sum_univ_two]; ring

lemma snd_gmat (j : ℤ) (v : Fin 2 → ℤ) : (gmat j *ᵥ v) 1 = v 1 + 4 * pc j v := by
  simp [pc, gmat, mulVec, dotProduct, Fin.sum_univ_two]; ring

lemma pc_adj (j : ℤ) (v : Fin 2 → ℤ) : pc j (adj2 (gmat j) *ᵥ v) = pc j v := by
  simp [pc, gmat, adj2, mulVec, dotProduct, Fin.sum_univ_two]; ring

lemma snd_adj (j : ℤ) (v : Fin 2 → ℤ) : (adj2 (gmat j) *ᵥ v) 1 = v 1 - 4 * pc j v := by
  simp [pc, gmat, adj2, mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- The attracting set of positive powers of generator `q`. -/
def ppX {k : ℕ} (q : Gen k) : Set NZ :=
  {v | v.1 1 ≠ 0 ∧ 0 ≤ pc q.idx v.1 * v.1 1 ∧ |pc q.idx v.1| < |v.1 1|}

/-- The attracting set of negative powers of generator `q`. -/
def ppY {k : ℕ} (q : Gen k) : Set NZ :=
  {v | pc q.idx v.1 * v.1 1 < 0 ∧ |pc q.idx v.1| < |v.1 1|}

lemma arith_X (p w : ℤ) (hnz : p ≠ 0 ∨ w ≠ 0) (hY : ¬ (p * w < 0 ∧ |p| < |w|)) :
    w + 4 * p ≠ 0 ∧ 0 ≤ p * (w + 4 * p) ∧ |p| < |w + 4 * p| := by
  rcases lt_trichotomy p 0 with hp | rfl | hp <;> rcases lt_trichotomy w 0 with hw | rfl | hw
  · refine ⟨by omega, by nlinarith, ?_⟩
    rw [abs_of_neg hp, abs_of_neg (by omega)]; omega
  · refine ⟨by omega, by nlinarith, ?_⟩
    rw [abs_of_neg hp, abs_of_neg (by omega)]; omega
  · have h1 : |w| ≤ |p| := by
      by_contra hc; push Not at hc; exact hY ⟨by nlinarith, hc⟩
    rw [abs_of_neg hp, abs_of_pos hw] at h1
    refine ⟨by omega, by nlinarith, ?_⟩
    rw [abs_of_neg hp, abs_of_neg (by omega)]; omega
  · refine ⟨by omega, by simp, ?_⟩; simp [abs_of_neg hw]; omega
  · simp at hnz
  · refine ⟨by omega, by simp, ?_⟩; simp [abs_of_pos hw, hw]
  · have h1 : |w| ≤ |p| := by
      by_contra hc; push Not at hc; exact hY ⟨by nlinarith, hc⟩
    rw [abs_of_pos hp, abs_of_neg hw] at h1
    refine ⟨by omega, by nlinarith, ?_⟩
    rw [abs_of_pos hp, abs_of_pos (by omega)]; omega
  · refine ⟨by omega, by nlinarith, ?_⟩
    rw [abs_of_pos hp, abs_of_pos (by omega)]; omega
  · refine ⟨by omega, by nlinarith, ?_⟩
    rw [abs_of_pos hp, abs_of_pos (by omega)]; omega

lemma arith_Y (p w : ℤ) (hnz : p ≠ 0 ∨ w ≠ 0) (hX : ¬ (w ≠ 0 ∧ 0 ≤ p * w ∧ |p| < |w|)) :
    p * (w - 4 * p) < 0 ∧ |p| < |w - 4 * p| := by
  rcases lt_trichotomy p 0 with hp | rfl | hp <;> rcases lt_trichotomy w 0 with hw | rfl | hw
  · have h1 : |w| ≤ |p| := by
      by_contra hc; push Not at hc; exact hX ⟨by omega, by nlinarith, hc⟩
    rw [abs_of_neg hp, abs_of_neg hw] at h1
    refine ⟨by nlinarith, ?_⟩
    rw [abs_of_neg hp, abs_of_pos (by omega)]; omega
  · refine ⟨by nlinarith, ?_⟩
    rw [abs_of_neg hp, abs_of_pos (by omega)]; omega
  · refine ⟨by nlinarith, ?_⟩
    rw [abs_of_neg hp, abs_of_pos (by omega)]; omega
  · exfalso; exact hX ⟨by omega, by simp, by simp [abs_of_neg hw]; omega⟩
  · simp at hnz
  · exfalso; exact hX ⟨by omega, by simp, by simp [abs_of_pos hw, hw]⟩
  · refine ⟨by nlinarith, ?_⟩
    rw [abs_of_pos hp, abs_of_neg (by omega)]; omega
  · refine ⟨by nlinarith, ?_⟩
    rw [abs_of_pos hp, abs_of_neg (by omega)]; omega
  · have h1 : |w| ≤ |p| := by
      by_contra hc; push Not at hc; exact hX ⟨by omega, by nlinarith, hc⟩
    rw [abs_of_pos hp, abs_of_pos hw] at h1
    refine ⟨by nlinarith, ?_⟩
    rw [abs_of_pos hp, abs_of_neg (by omega)]; omega

lemma nz_pc {j : ℤ} (v : NZ) : pc j v.1 ≠ 0 ∨ v.1 1 ≠ 0 := by
  by_contra h
  push Not at h
  apply v.2
  funext i
  obtain ⟨h1, h2⟩ := h
  simp only [pc, h2, mul_zero, sub_zero] at h1
  fin_cases i
  · simpa using h1
  · simpa using h2

lemma near_unique {j j' : ℤ} {v : Fin 2 → ℤ} (h : |pc j v| < |v 1|) (h' : |pc j' v| < |v 1|) :
    j = j' := by
  by_contra hne
  have hd : pc j v - pc j' v = 4 * (j' - j) * v 1 := by simp only [pc]; ring
  have h1 : |pc j v - pc j' v| < 2 * |v 1| := by
    calc |pc j v - pc j' v| ≤ |pc j v| + |pc j' v| := abs_sub _ _
      _ < 2 * |v 1| := by linarith
  rw [hd, abs_mul, abs_mul] at h1
  have h2 : (1 : ℤ) ≤ |j' - j| := Int.one_le_abs (sub_ne_zero.2 (Ne.symm hne))
  have h3 : 0 ≤ |v 1| := abs_nonneg _
  norm_num at h1
  nlinarith

theorem phi_injective (k : ℕ) : Function.Injective (phi k) := by
  apply FreeGroup.injective_lift_of_ping_pong genSL ppX ppY
  · intro q
    refine ⟨⟨![(4 * q.idx : ℤ), 1], by intro h; have := congrFun h 1; simp at this⟩, ?_⟩
    simp [ppX, pc]
  · intro q q' hne
    refine Set.disjoint_left.2 fun v hv hv' => hne (Gen.idx_injective ?_)
    exact_mod_cast near_unique hv.2.2 hv'.2.2
  · intro q q' hne
    refine Set.disjoint_left.2 fun v hv hv' => hne (Gen.idx_injective ?_)
    exact_mod_cast near_unique hv.2 hv'.2
  · intro q q'
    refine Set.disjoint_left.2 fun v hv hv' => ?_
    have he : q = q' := Gen.idx_injective (by exact_mod_cast near_unique hv.2.2 hv'.2)
    subst he
    have := hv.2.1; have := hv'.1; omega
  · intro q
    rw [Set.smul_set_subset_iff]
    intro v hv
    have hv' : ¬ (pc q.idx v.1 * v.1 1 < 0 ∧ |pc q.idx v.1| < |v.1 1|) := hv
    obtain ⟨h1, h2, h3⟩ := arith_X _ _ (nz_pc v) hv'
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [NZ.smul_val, genSL, pc_gmat, snd_gmat] <;> assumption
  · intro q
    rw [Set.smul_set_subset_iff]
    intro v hv
    have hv' : ¬ (v.1 1 ≠ 0 ∧ 0 ≤ pc q.idx v.1 * v.1 1 ∧ |pc q.idx v.1| < |v.1 1|) := hv
    obtain ⟨h1, h2⟩ := arith_Y _ _ (nz_pc v) hv'
    have hinv : (((genSL q)⁻¹ : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
        adj2 (gmat q.idx) := by
      rw [adj2_eq_adjugate, Matrix.SpecialLinearGroup.coe_inv]; rfl
    refine ⟨?_, ?_⟩ <;>
      simp only [Pi.inv_apply, NZ.smul_val, hinv, pc_adj, snd_adj] <;> assumption

/-! ### The image lies in `Γ(4)` -/

lemma genSL_mem_gamma4 {k : ℕ} (q : Gen k) : genSL q ∈ CongruenceSubgroup.Gamma 4 := by
  rw [CongruenceSubgroup.Gamma_mem]
  simp only [genSL, gmat, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one]
  have h16 : (16 : ZMod 4) = 0 := by decide
  have h64 : (64 : ZMod 4) = 0 := by decide
  have h4 : (4 : ZMod 4) = 0 := by decide
  push_cast
  simp [h16, h64, h4]

theorem phi_mem_gamma4 (k : ℕ) (w : FreeGroup (Gen k)) : phi k w ∈ CongruenceSubgroup.Gamma 4 :=
  FreeGroup.range_lift_le (by rintro _ ⟨q, rfl⟩; exact genSL_mem_gamma4 q) ⟨w, rfl⟩

end Tang
