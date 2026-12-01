import QuiverMutation.Collatz.Tern.Group
import QuiverMutation.WordProblem.TwoGen

/-!
# The ternary presentation and its Collatz correspondence

`docs/collatz/BAND-BLUEPRINT.md`, §2 (B1.4–B1.5).

* `gens3 : Fin 6 → CG3` (the model images of `a, b, t, s, c, p`) satisfies all ten relators (`relators3_hold`), giving
  **`ternHom : PresentedGroup (relSet ternRels) →* CG3`**;
* `ternA_eval`: `W₃(n) = a^n` in any group where `p a p⁻¹ = a³`;
* **`isTrivial_ternWord_iff : IsTrivial ternRels (ternWord n) ↔ ∃ k, collatz^[k] n = 1`**;
* `gens3_inf`: every generator image has infinite order in `CG3`.
-/

namespace Collatz.Tern

open WordProblem Multiplicative Collatz

/-! ### The generator images -/

/-- `B3 ↪ CG3`. -/
noncomputable def ιK : B3 →* CG3 := HNNExtension.of.comp tern3Tower.emb

theorem ιK_injective : Function.Injective ιK := fun _ _ h =>
  tern3Tower.inj (HNNExtension.of_injective (φ := MulEquiv.refl tGen3) h)

/-- The images of `a, b, t, s, c, p` in `CG3`. -/
noncomputable def gens3 : Fin 6 → CG3 :=
  ![ιK A3, ιK b3, HNNExtension.of tL3, HNNExtension.of sL3, HNNExtension.t, ιK P3]

theorem tL3_conj (g : B3) (h : tL3 * tern3Tower.emb (θ3 1 0 g) = tern3Tower.emb (θ3 2 0 g) * tL3) :
    HNNExtension.of tL3 * ιK (θ3 1 0 g) = ιK (θ3 2 0 g) * HNNExtension.of tL3 := by
  simp only [ιK, MonoidHom.comp_apply, ← map_mul, h]

theorem sL3_conj (g : B3) (h : sL3 * tern3Tower.emb (θ3 6 4 g) = tern3Tower.emb (θ3 2 1 g) * sL3) :
    HNNExtension.of sL3 * ιK (θ3 6 4 g) = ιK (θ3 2 1 g) * HNNExtension.of sL3 := by
  simp only [ιK, MonoidHom.comp_apply, ← map_mul, h]

theorem cΓ_zero : cΓ 0 = 1 := by simp [cΓ]

theorem bb3_aΓ_pow (m : ℤ) : bb3 (cΓ m) = A3 ^ m * b3 * (A3 ^ m)⁻¹ := by
  rw [bb3_eq, cΓ, A3, map_zpow]

/-- `t a = a² t`. -/
theorem rel_ta : gens3 2 * gens3 0 = gens3 0 ^ 2 * gens3 2 := by
  have h := tL3_conj A3 (tL3_rel A3)
  rw [θ3_A3, θ3_A3, zpow_one, map_zpow] at h
  simpa [gens3] using h

/-- `t b = b t`. -/
theorem rel_tb : gens3 2 * gens3 1 = gens3 1 * gens3 2 := by
  have h := tL3_conj b3 (tL3_rel b3)
  rw [θ3_b3, θ3_b3, cΓ_zero, ← b3] at h
  simpa [gens3] using h

/-- `t p = p t`. -/
theorem rel_tp : gens3 2 * gens3 5 = gens3 5 * gens3 2 := by
  have h := tL3_conj P3 (tL3_rel P3)
  rw [θ3_P3, θ3_P3] at h
  simpa [gens3] using h

/-- `s a⁶ = a² s`. -/
theorem rel_sa : gens3 3 * gens3 0 ^ 6 = gens3 0 ^ 2 * gens3 3 := by
  have h := sL3_conj A3 (sL3_rel A3)
  rw [θ3_A3, θ3_A3, map_zpow, map_zpow] at h
  simpa [gens3] using h

/-- `s b₄ = b₁ s`. -/
theorem rel_sb : gens3 3 * (gens3 0 ^ 4 * gens3 1 * (gens3 0 ^ 4)⁻¹) =
    (gens3 0 * gens3 1 * (gens3 0)⁻¹) * gens3 3 := by
  have h := sL3_conj b3 (sL3_rel b3)
  rw [θ3_b3, θ3_b3, bb3_aΓ_pow, bb3_aΓ_pow] at h
  simp only [map_mul, map_inv, map_zpow, zpow_one] at h
  simpa [gens3] using h

/-- `s p = p s`. -/
theorem rel_sp : gens3 3 * gens3 5 = gens3 5 * gens3 3 := by
  have h := sL3_conj P3 (sL3_rel P3)
  rw [θ3_P3, θ3_P3] at h
  simpa [gens3] using h

/-- `p a p⁻¹ = a³`. -/
theorem rel_pa : gens3 5 * gens3 0 * (gens3 5)⁻¹ = gens3 0 ^ 3 := by
  have h := congrArg ιK P3_A3
  simp only [map_mul, map_inv, map_zpow] at h
  simpa [gens3] using h

theorem c_comm (g : tern3Tower.P) (hg : g ∈ tGen3) :
    (HNNExtension.t : CG3) * HNNExtension.of g = HNNExtension.of g * HNNExtension.t :=
  (t_comm_iff tGen3 g).2 hg

theorem bx1_eq : tern3Tower.emb (bx 1) = tern3Tower.emb A3 * tern3Tower.emb b3 * (tern3Tower.emb A3)⁻¹ := by
  have : bx 1 = bb3 (cΓ 1) := by
    rw [bx, cΓ, aΓ_zpow]; simp
  rw [this, bb3_aΓ_pow, zpow_one, map_mul, map_mul, map_inv]

/-- `c b₁ = b₁ c`. -/
theorem rel_cb : gens3 4 * (gens3 0 * gens3 1 * (gens3 0)⁻¹) = (gens3 0 * gens3 1 * (gens3 0)⁻¹) * gens3 4 := by
  have h := c_comm _ bx1_mem
  rw [bx1_eq] at h
  simpa [gens3, ιK] using h

theorem rel_ct : gens3 4 * gens3 2 = gens3 2 * gens3 4 := c_comm _ tL3_mem

theorem rel_cs : gens3 4 * gens3 3 = gens3 3 * gens3 4 := c_comm _ sL3_mem

/-! ### The relators hold -/

theorem evalW_liftW {Q : Type*} [Group Q] (g : Fin 6 → Q) (w : Word 5) :
    evalW g (liftW w) = evalW (fun j => g (Fin.castSucc j)) w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨i, b⟩ := p
    simp only [liftW, List.map_cons, evalW_cons] at ih ⊢
    rw [← ih]

theorem evalW_aPow' {Q : Type*} [Group Q] (g : Fin 5 → Q) (m : ℕ) : evalW g (aPow m) = g ga ^ m := by
  simp [aPow]

theorem evalW_bnWord' {Q : Type*} [Group Q] (g : Fin 5 → Q) (m : ℕ) :
    evalW g (bnWord m) = g ga ^ m * g gb * (g ga ^ m)⁻¹ := by
  simp [bnWord, aPow, mul_assoc]

theorem relators3_hold (r : Word 6) (hr : r ∈ ternRels) : evalW gens3 r = 1 := by
  rcases List.mem_append.1 hr with h | h
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
    rw [evalW_liftW]
    set g : Fin 5 → CG3 := fun j => gens3 (Fin.castSucc j) with hg
    have g0 : g ga = gens3 0 := rfl
    have g1 : g gb = gens3 1 := rfl
    have g2 : g gt = gens3 2 := rfl
    have g3 : g gs = gens3 3 := rfl
    have g4 : g gc = gens3 4 := rfl
    simp only [collatzRels, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [conjRel_eq_one_iff, evalW_aPow', evalW_aPow', g0, g2, pow_one]; exact rel_ta
    · rw [conjRel_eq_one_iff]; simp only [evalW_cons, evalW_nil, cond_true, mul_one, g1, g2]; exact rel_tb
    · rw [conjRel_eq_one_iff, evalW_aPow', evalW_aPow', g0, g3]; exact rel_sa
    · rw [conjRel_eq_one_iff, evalW_bnWord', evalW_bnWord', g0, g1, g3, pow_one]; exact rel_sb
    · rw [commC_eq_one_iff]; simp only [evalW_cons, evalW_nil, cond_true, mul_one, g2, g4]; exact rel_ct
    · rw [commC_eq_one_iff]; simp only [evalW_cons, evalW_nil, cond_true, mul_one, g3, g4]; exact rel_cs
    · rw [commC_eq_one_iff, evalW_bnWord', g0, g1, g4, pow_one]; exact rel_cb
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · have e : evalW gens3 carryRel = (gens3 5 * gens3 0 * (gens3 5)⁻¹) * (gens3 0 ^ 3)⁻¹ := by
        simp [carryRel, evalW]; group
      rw [e, rel_pa, mul_inv_cancel]
    · have e : evalW gens3 (pComm 2) = (gens3 5 * gens3 2) * (gens3 2 * gens3 5)⁻¹ := by
        simp [pComm, evalW]; group
      rw [e, rel_tp, mul_inv_cancel]
    · have e : evalW gens3 (pComm 3) = (gens3 5 * gens3 3) * (gens3 3 * gens3 5)⁻¹ := by
        simp [pComm, evalW]; group
      rw [e, rel_sp, mul_inv_cancel]

theorem relSet3_hold : ∀ r ∈ relSet ternRels, FreeGroup.lift gens3 r = 1 := by
  rintro _ ⟨w, hw, rfl⟩
  rw [lift_mk_eq_evalW]
  exact relators3_hold w hw

/-- **The ternary presented group maps onto the model.** -/
noncomputable def ternHom : PresentedGroup (relSet ternRels) →* CG3 :=
  PresentedGroup.toGroup relSet3_hold

/-! ### The ternary spelling -/

/-- `W₃(n) = a^n` wherever `p a p⁻¹ = a³`. -/
theorem ternA_eval {H : Type*} [Group H] (g : Fin 6 → H) (hc : g 5 * g 0 * (g 5)⁻¹ = g 0 ^ 3) :
    ∀ n, evalW g (ternA n) = g 0 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [ternA]
    · have hq : (n + 1) / 3 < n + 1 := by omega
      have hpow : ∀ q : ℕ, g 5 * g 0 ^ q * (g 5)⁻¹ = g 0 ^ (3 * q) := by
        intro q
        rw [← conj_pow, hc, ← pow_mul]
      rw [ternA]
      by_cases h0 : (n + 1) / 3 = 0
      · rw [if_pos h0]
        simp only [evalW_append, evalW_replicate, cond_true, Matrix.cons_val_zero, evalW_nil, mul_one]
        congr 1
        omega
      · rw [if_neg h0]
        simp only [evalW_append, evalW_replicate, cond_true, evalW_cons, cond_false, evalW_nil,
          mul_one]
        rw [ih _ hq]
        have key := hpow ((n + 1) / 3)
        calc _ = g 0 ^ ((n + 1) % 3) * (g 5 * g 0 ^ ((n + 1) / 3) * (g 5)⁻¹) := by group
          _ = g 0 ^ ((n + 1) % 3) * g 0 ^ (3 * ((n + 1) / 3)) := by rw [key]
          _ = g 0 ^ (n + 1) := by rw [← pow_add]; congr 1; omega

theorem evalW_ternBn {H : Type*} [Group H] (g : Fin 6 → H) (hc : g 5 * g 0 * (g 5)⁻¹ = g 0 ^ 3) (n : ℕ) :
    evalW g (ternBn n) = g 0 ^ n * g 1 * (g 0 ^ n)⁻¹ := by
  simp [ternBn, ternA_eval g hc, mul_assoc]

theorem evalW_ternWord {H : Type*} [Group H] (g : Fin 6 → H) (hc : g 5 * g 0 * (g 5)⁻¹ = g 0 ^ 3) (n : ℕ) :
    evalW g (ternWord n) = g 4 * evalW g (ternBn n) * (g 4)⁻¹ * (evalW g (ternBn n))⁻¹ := by
  simp [ternWord, commC6, mul_assoc]

/-! ### The Collatz correspondence -/

theorem gens3_bn (n : ℕ) : gens3 0 ^ n * gens3 1 * (gens3 0 ^ n)⁻¹ = bG3 n := by
  rw [bG3, ← cΓ, bb3_aΓ_pow]
  simp [gens3, ιK, map_mul, map_inv, map_zpow]

/-- **The ternary word problem encodes Collatz.** -/
theorem isTrivial_ternWord_iff (n : ℕ) : IsTrivial ternRels (ternWord n) ↔ ∃ k, collatz^[k] n = 1 := by
  rw [← natCast_mem_compOne_iff, ← collatz3_ac]
  constructor
  · intro h
    rw [isTrivial_iff_mk] at h
    have h2 := congrArg ternHom h
    rw [ternHom, toGroup_mk, map_one, evalW_ternWord gens3 rel_pa, evalW_ternBn gens3 rel_pa,
      gens3_bn] at h2
    have h3 := mul_inv_eq_one.1 h2
    rw [mul_inv_eq_iff_eq_mul] at h3
    exact h3
  · intro h
    have hconv : ∃ k, collatz^[k] n = 1 := by
      rw [← natCast_mem_compOne_iff, ← collatz3_ac]; exact h
    have h5 := (isTrivial_collatzWord_iff' n).2 hconv
    rw [isTrivial_iff_mk] at h5 ⊢
    -- map the five-generator presented group into the ternary one
    have hrel : ∀ r ∈ relSet collatzRels,
        FreeGroup.lift (fun j : Fin 5 => (PresentedGroup.of (Fin.castSucc j) :
          PresentedGroup (relSet ternRels))) r = 1 := by
      rintro _ ⟨w, hw, rfl⟩
      rw [lift_mk_eq_evalW, ← evalW_liftW (fun j => (PresentedGroup.of j : PresentedGroup (relSet ternRels))),
        evalW_of]
      exact mk_relator_eq_one (List.mem_append_left _ (List.mem_map_of_mem hw))
    have h6 := congrArg (PresentedGroup.toGroup hrel) h5
    rw [toGroup_mk, map_one] at h6
    -- compare the two spellings
    set G := PresentedGroup (relSet ternRels)
    have hc : (PresentedGroup.of 5 : G) * PresentedGroup.of 0 * (PresentedGroup.of 5)⁻¹ =
        (PresentedGroup.of 0) ^ 3 := by
      have := mk_relator_eq_one (rels := ternRels) (r := carryRel) (by simp [ternRels])
      rw [← evalW_of] at this
      simp only [carryRel, evalW_cons, evalW_nil, cond_true, cond_false, mul_one] at this
      have e : (PresentedGroup.of 5 : G) * PresentedGroup.of 0 * (PresentedGroup.of 5)⁻¹ * ((PresentedGroup.of 0) ^ 3)⁻¹ = 1 := by
        rw [← this]; group
      exact mul_inv_eq_one.1 e
    have e5 : evalW (fun j : Fin 5 => (PresentedGroup.of (Fin.castSucc j) : G)) (collatzWord n) =
        PresentedGroup.of 4 * ((PresentedGroup.of 0 ^ n * PresentedGroup.of 1 * (PresentedGroup.of 0 ^ n)⁻¹) *
          ((PresentedGroup.of 4)⁻¹ *
            (PresentedGroup.of 0 ^ n * PresentedGroup.of 1 * (PresentedGroup.of 0 ^ n)⁻¹)⁻¹)) := by
      simp only [collatzWord, commC, evalW_cons, evalW_append, evalW_invWord, evalW_bnWord', cond_true,
        cond_false]
      rfl
    rw [← evalW_of, evalW_ternWord _ hc, evalW_ternBn _ hc]
    rw [e5] at h6
    rw [← h6]
    group

/-! ### Infinite order of the generator images -/

theorem zpow_eq_one_of_hom {Q : Type*} [Group Q] (χ : Q →* Multiplicative ℤ) {g : Q} (hg : χ g = ofAdd 1)
    {n : ℤ} (h : g ^ n = 1) : n = 0 := by
  have h1 : (ofAdd (1 : ℤ)) ^ n = 1 := by rw [← hg, ← map_zpow, h, map_one]
  have h2 : ofAdd (n • (1 : ℤ)) = ofAdd 0 := by rw [ofAdd_zsmul, h1, ofAdd_zero]
  simpa using ofAdd.injective h2

/-- The letter count of `t`/`s` (letter `i`). -/
noncomputable def letterHom (i : ℕ) : CG3 →* Multiplicative ℤ :=
  HNNExtension.lift (towerLift tern3Data 1 (fun j => if j = i then ofAdd 1 else 1) (fun _ _ _ => by simp))
    1 (fun _ => by simp)

theorem letterHom_letter (i : ℕ) (hi : i < 2) :
    letterHom i (HNNExtension.of (tern3Tower.letter i)) = ofAdd 1 := by
  rw [letterHom, HNNExtension.lift_of]
  show towerLift tern3Data 1 _ _ ((tower B3 tern3Data).letter i) = _
  rw [towerLift_letter _ _ _ _ i (by simpa [tern3Data] using hi), if_pos rfl]

theorem gens3_inf (j : Fin 6) (n : ℤ) (h : gens3 j ^ n = 1) : n = 0 := by
  fin_cases j
  · -- a
    have h1 : A3 ^ n = 1 := ιK_injective (by rw [map_zpow, map_one]; exact h)
    rw [A3, ← map_zpow] at h1
    have h2 : aΓ ^ n = 1 := SemidirectProduct.inr_injective (h1.trans (map_one _).symm)
    rw [aΓ_zpow] at h2
    have h3 : (ofAdd ((n : ℤ) : Z3) : Multiplicative Z3) = 1 :=
      SemidirectProduct.inl_injective (h2.trans (map_one _).symm)
    have h4 : ((n : ℤ) : Z3) = ((0 : ℤ) : Z3) := by simpa using congrArg toAdd h3
    exact intCast_z3_injective h4
  · -- b
    have h1 : b3 ^ n = 1 := ιK_injective (by rw [map_zpow, map_one]; exact h)
    rw [b3, bb3, ← map_zpow] at h1
    have h2 : (FreeGroup.of (1 : Γ)) ^ n = 1 :=
      SemidirectProduct.inl_injective (h1.trans (map_one _).symm)
    exact zpow_eq_one_of_hom (FreeGroup.lift fun _ => ofAdd 1) (by simp) h2
  · exact zpow_eq_one_of_hom (letterHom 0) (letterHom_letter 0 (by norm_num)) h
  · exact zpow_eq_one_of_hom (letterHom 1) (letterHom_letter 1 (by norm_num)) h
  · exact zpow_eq_one_of_hom (HNNExtension.lift (1 : tern3Tower.P →* Multiplicative ℤ) (ofAdd 1)
      (fun _ => by simp)) (HNNExtension.lift_t _ _ _) h
  · -- p
    have h1 : P3 ^ n = 1 := ιK_injective (by rw [map_zpow, map_one]; exact h)
    rw [P3, ← map_zpow] at h1
    have h2 : pΓ ^ n = 1 := SemidirectProduct.inr_injective (h1.trans (map_one _).symm)
    rw [pΓ, ← map_zpow] at h2
    have h3 : (ofAdd (1 : ℤ)) ^ n = 1 := SemidirectProduct.inr_injective (h2.trans (map_one _).symm)
    exact zpow_eq_one_of_hom (MonoidHom.id _) rfl h3

end Collatz.Tern
