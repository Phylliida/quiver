import QuiverMutation.TheoremA

/-!
# Seed orders (writeup Proposition `seedorder`)

For a seed `t` of the cluster pattern of an upper labelled acyclic `B⁰`, let `σ` list the `c`-vectors
in the Speyer–Thomas order (positive ones first, product of reflections `= Φ`), and `w_a` the
`c`-vector in position `a`. Then
* (a) `(χ₀(w_a, w_b))_{a,b} = U(B^t, σ)` (Igusa–Schiffler and `B^t = C_tᵀB⁰C_t`);
* (b) `StOk(U(B^t, σ), ε)` for the signs `ε_a` of the `w_a`;
* (c) the reflections `s_{w_a}` generate `W` (Baumeister–Dyer–Stump–Wegener).

Consequently the *transport map* `L : e_a ↦ w_a` is an isometry `χ_U → χ₀` with `L c_U = Φ L`
(`transport_coxeter`).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- A skew matrix is `Uᵀ - U` for its companion `U = U(B, id)`. -/
lemma skew_eq_companion {B : Mat n} (hB : IsSkew B) : B = (companion B)ᵀ - companion B := by
  ext a b
  simp only [companion, sub_apply, transpose_apply]
  rcases lt_trichotomy a b with h | rfl | h
  · simp [ne_of_lt h, ne_of_gt h, h, not_lt_of_gt h]
  · have := hB a a; simp; omega
  · simp [ne_of_lt h, ne_of_gt h, h, not_lt_of_gt h, hB b a]

lemma bil_cartan_eq (hskew : ∀ {B : Mat n}, IsSkew B → UpperLabelled B →
    cartan B = companion B + (companion B)ᵀ) {B : Mat n} (hB : IsSkew B) (hup : UpperLabelled B)
    (x y : Vec n) :
    bil (cartan B) x y = bil (companion B) x y + bil (companion B) y x := by
  rw [hskew hB hup]
  simp only [bil, add_mulVec, dotProduct_add]
  congr 1
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]

/-- **Proposition `seedorder`.** -/
theorem seedOrder {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (ks : List (Fin n)) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ a b, bil (companion B0) ((seedOf B0 ks).cvec (σ a)) ((seedOf B0 ks).cvec (σ b)) =
        companionAt (seedOf B0 ks).B σ a b) ∧
      StOk (companionAt (seedOf B0 ks).B σ)
        (fun a => if Nonneg ((seedOf B0 ks).cvec (σ a)) then 1 else -1) ∧
      (∀ i, ∃ L : List (Fin n), reflMat (cartan B0) (simple i) =
        (L.map fun a => reflMat (cartan B0) ((seedOf B0 ks).cvec (σ a))).prod) ∧
      (∀ a b, a < b → ¬ (Nonpos ((seedOf B0 ks).cvec (σ a)) ∧
        Nonneg ((seedOf B0 ks).cvec (σ b)))) ∧
      (∀ a, IsRealRoot (cartan B0) ((seedOf B0 ks).cvec (σ a))) := by
  set t := seedOf B0 ks
  have hS := isCartanLike_cartan hskew
  obtain ⟨hroots, hob, τ, hpos, hcox⟩ :=
    (speyerThomas B0 hskew hup t.cvec).1 ⟨ks, 1, fun _ => rfl⟩
  have hwroot : ∀ a, IsRealRoot (cartan B0) (t.cvec (τ a)) := fun a => hroots (τ a)
  have hIS := igusaSchiffler B0 hskew hup (fun a => t.cvec (τ a)) hwroot hcox
  have hbc := bil_cartan_eq (fun h1 h2 => cartan_eq_companion_add h1 h2) hskew hup
  have hdiag : ∀ a, bil (companion B0) (t.cvec (τ a)) (t.cvec (τ a)) = 1 := by
    intro a
    have := (hwroot a).bil_self hS
    rw [hbc] at this; omega
  have hNZ := exchange_eq_cT_mul_mul_c B0 hskew hup ks
  have hB0 := skew_eq_companion hskew
  have hB : ∀ a b, t.B (τ a) (τ b) = bil (companion B0) (t.cvec (τ b)) (t.cvec (τ a)) -
      bil (companion B0) (t.cvec (τ a)) (t.cvec (τ b)) := by
    intro a b
    rw [hNZ, transpose_mul_mul_apply]
    change t.cvec (τ a) ⬝ᵥ (B0 *ᵥ t.cvec (τ b)) = _
    calc t.cvec (τ a) ⬝ᵥ (B0 *ᵥ t.cvec (τ b))
        = t.cvec (τ a) ⬝ᵥ ((companion B0)ᵀ *ᵥ t.cvec (τ b)) -
          t.cvec (τ a) ⬝ᵥ (companion B0 *ᵥ t.cvec (τ b)) := by
          conv_lhs => rw [hB0]
          rw [sub_mulVec, dotProduct_sub]
      _ = _ := by
          simp only [bil]
          rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hsgn : ∀ c, (Nonneg (t.cvec (τ c)) ∨ Nonpos (t.cvec (τ c))) :=
    fun c => (realRoot_nonneg_xor hskew (hwroot c)).1
  refine ⟨τ, fun a b => ?_, fun a b hab => ⟨fun heq => ?_, fun ha hb => ?_⟩, fun i => ?_,
    hpos, hwroot⟩
  · -- (a)
    simp only [companionAt, companion, relabel_apply]
    rcases lt_trichotomy a b with h | rfl | h
    · rw [if_neg (ne_of_lt h), if_pos h]
      have := hB a b; rw [hIS a b h] at this
      linarith
    · simp only [if_true]; exact hdiag a
    · rw [if_neg (ne_of_gt h), if_neg (not_lt_of_gt h)]
      exact hIS b a h
  · -- (b), same signs
    simp only [companionAt, companion, relabel_apply, if_neg (ne_of_lt hab), if_pos hab]
    have hgram : -t.B (τ a) (τ b) = bil (cartan B0) (t.cvec (τ a)) (t.cvec (τ b)) := by
      rw [hB a b, hbc, hIS a b hab]; ring
    rw [hgram]
    refine hob (τ a) (τ b) (τ.injective.ne (ne_of_lt hab)) ?_
    by_cases ha : Nonneg (t.cvec (τ a))
    · have hb : Nonneg (t.cvec (τ b)) := by
        by_contra hb; simp only [if_pos ha, if_neg hb] at heq; norm_num at heq
      exact Or.inl ⟨ha, hb⟩
    · have hb : ¬ Nonneg (t.cvec (τ b)) := by
        intro hb; simp only [if_neg ha, if_pos hb] at heq; norm_num at heq
      exact Or.inr ⟨(hsgn a).resolve_left ha, (hsgn b).resolve_left hb⟩
  · -- (b), negative before positive: impossible in the Speyer–Thomas order
    exfalso
    have hna : ¬ Nonneg (t.cvec (τ a)) := by
      intro h; simp only [if_pos h] at ha; norm_num at ha
    have hpb : Nonneg (t.cvec (τ b)) := by
      by_contra h; simp only [if_neg h] at hb; norm_num at hb
    exact hpos a b hab ⟨(hsgn a).resolve_left hna, hpb⟩
  · -- (c)
    exact bdsw_generate B0 hskew hup (fun a => t.cvec (τ a)) hwroot hcox i

/-- If `Pᵀ V P = W` for upper unitriangular `V, W` (and hence `P` is invertible), then the Coxeter
matrices satisfy `c_V P = P c_W`. -/
lemma coxeter_conj_of_gram {V W P : Mat n} (hV : IsUnitri V) (hW : IsUnitri W)
    (hgram : Pᵀ * V * P = W) :
    reflProd (V + Vᵀ) simple * P = P * reflProd (W + Wᵀ) simple := by
  have hdetP : IsUnit P.det := by
    have h1 : W.det = 1 := det_eq_one_of_unitri hW
    rw [← hgram, det_mul, det_mul, det_transpose, det_eq_one_of_unitri hV, mul_one] at h1
    exact IsUnit.of_mul_eq_one _ h1
  set Pinv := P⁻¹
  have hPP : P * Pinv = 1 := mul_nonsing_inv P hdetP
  have hVc : V * reflProd (V + Vᵀ) simple = -Vᵀ := mul_reflProd_simple hV
  have hWc : W * reflProd (W + Wᵀ) simple = -Wᵀ := mul_reflProd_simple hW
  have hdetV : IsUnit V.det := by rw [det_eq_one_of_unitri hV]; exact isUnit_one
  have hL : (V⁻¹ * Pinvᵀ) * (Pᵀ * V) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Pinvᵀ, ← transpose_mul, hPP, transpose_one,
      Matrix.one_mul, nonsing_inv_mul V hdetV]
  have heq : (Pᵀ * V) * (reflProd (V + Vᵀ) simple * P) =
      (Pᵀ * V) * (P * reflProd (W + Wᵀ) simple) := by
    calc (Pᵀ * V) * (reflProd (V + Vᵀ) simple * P) = Pᵀ * (V * reflProd (V + Vᵀ) simple) * P := by
          simp only [Matrix.mul_assoc]
      _ = -Wᵀ := by rw [hVc, ← hgram]; simp [transpose_mul, Matrix.mul_assoc]
      _ = W * reflProd (W + Wᵀ) simple := hWc.symm
      _ = (Pᵀ * V) * (P * reflProd (W + Wᵀ) simple) := by
          rw [← hgram]; simp only [Matrix.mul_assoc]
  calc reflProd (V + Vᵀ) simple * P
      = (V⁻¹ * Pinvᵀ) * (Pᵀ * V) * (reflProd (V + Vᵀ) simple * P) := by rw [hL, Matrix.one_mul]
    _ = (V⁻¹ * Pinvᵀ) * (Pᵀ * V) * (P * reflProd (W + Wᵀ) simple) := by
        rw [Matrix.mul_assoc _ (Pᵀ * V), heq, ← Matrix.mul_assoc]
    _ = P * reflProd (W + Wᵀ) simple := by rw [hL, Matrix.one_mul]

/-- **Transport at a seed order**: with `L = colMat w`, `L c_U = Φ L` for `U = U(B^t, σ)`. -/
lemma transport_coxeter {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    {t : Seed n} {σ : Equiv.Perm (Fin n)}
    (hgram : ∀ a b, bil (companion B0) (t.cvec (σ a)) (t.cvec (σ b)) = companionAt t.B σ a b) :
    coxeter B0 * colMat (fun a => t.cvec (σ a)) =
      colMat (fun a => t.cvec (σ a)) * reflProd (companionAt t.B σ + (companionAt t.B σ)ᵀ) simple := by
  have hG : (colMat fun a => t.cvec (σ a))ᵀ * companion B0 * colMat (fun a => t.cvec (σ a)) =
      companionAt t.B σ := by
    ext a b; rw [transpose_colMat_mul_mul_apply]; exact hgram a b
  have := coxeter_conj_of_gram (companion_isUnitri B0) (companion_isUnitri _) hG
  rw [coxeter, cartan_eq_companion_add hskew hup]
  exact this

end QuiverMutation
