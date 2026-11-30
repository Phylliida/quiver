import QuiverMutation.UserImpl.RulesGen

/-!
# Soundness of the prefix rules from an obtuse shadow (WP4 of `TERMINATION-LEAN-BLUEPRINT.md`)

`PROVER-INSIGHTS.md` R4.1, R5.1. An **obtuse shadow** of a family `v : Fin k → Vec n` is a basis `σ` of its lattice
whose `χ`-Gram matrix is `1 − N` with `N ≥ 0` integral and strictly upper triangular, with `v = C σ` for an
integral `C ≥ 0` of determinant `±1`, and positive heights `ψ(σ)`. Statement S (WP3, Route A) provides one for
every subset of a visited family of a run ending obtuse with positive heights.

* `Shadow.inv_props`: `P = (1 − N)⁻¹` is upper unitriangular, entrywise `≥ 0`, and `P ≥ N` entrywise.
* `Shadow.jval_pos`: `J(v) > 0`, so rule J does not fire.
* `Shadow.bval_ge`: `b(v) ≥ Σ N_ab² ≥ 0`, so the `b < 0` clause does not fire.
-/

namespace QuiverMutation.UserImpl

open Matrix QuiverMutation.InfRun

variable {n k : ℕ}

/-- An obtuse shadow of the family `v` (for the Euler form `U` and the functional `ψ`). -/
structure Shadow (U : Mat n) (ψ : Fin n → ℝ) (v : Fin k → Vec n) where
  σ : Fin k → Vec n
  N : Matrix (Fin k) (Fin k) ℤ
  C : Matrix (Fin k) (Fin k) ℤ
  N_nonneg : ∀ a b, 0 ≤ N a b
  N_upper : ∀ a b, b ≤ a → N a b = 0
  gram : ∀ a b, bil U (σ a) (σ b) = (if a = b then 1 else 0) - N a b
  C_nonneg : ∀ a b, 0 ≤ C a b
  C_unit : IsUnit C.det
  v_eq : v = fun a => ∑ b, C a b • σ b
  ht_pos : ∀ a, 0 < ev ψ (σ a)

namespace Shadow

variable {U : Mat n} {ψ : Fin n → ℝ} {v : Fin k → Vec n} (sh : Shadow U ψ v)

/-- `N` as a real matrix. -/
def Nr : Matrix (Fin k) (Fin k) ℝ := sh.N.map (Int.cast : ℤ → ℝ)

lemma gramR_eq : gramR U sh.σ = 1 - sh.Nr := by
  ext a b
  rw [gramR_apply, sh.gram, Matrix.sub_apply, one_apply, Nr, map_apply]
  split_ifs <;> push_cast <;> ring

lemma Nr_nonneg (a b : Fin k) : 0 ≤ sh.Nr a b := by
  simp only [Nr, map_apply]; exact_mod_cast sh.N_nonneg a b

lemma Nr_upper (a b : Fin k) (h : b ≤ a) : sh.Nr a b = 0 := by
  simp only [Nr, map_apply, sh.N_upper a b h, Int.cast_zero]

lemma det_gram : (gramR U sh.σ).det = 1 := by
  rw [sh.gramR_eq]
  have hut : (1 - sh.Nr).BlockTriangular id := by
    intro a b hab
    have hab' : b < a := hab
    rw [Matrix.sub_apply, one_apply, if_neg (ne_of_gt hab'), sh.Nr_upper a b hab'.le, sub_zero]
  rw [Matrix.det_of_upperTriangular hut]
  refine Finset.prod_eq_one fun a _ => ?_
  simp [sh.Nr_upper a a le_rfl]

/-- `P = (1 − N)⁻¹`. -/
noncomputable def P : Matrix (Fin k) (Fin k) ℝ := (gramR U sh.σ)⁻¹

lemma P_rec (a b : Fin k) : sh.P a b = (if a = b then 1 else 0) + ∑ c, sh.Nr a c * sh.P c b := by
  have hu : IsUnit (gramR U sh.σ).det := by rw [sh.det_gram]; exact isUnit_one
  have h := mul_nonsing_inv (gramR U sh.σ) hu
  have h' : (1 - sh.Nr) * sh.P = 1 := by rw [← sh.gramR_eq]; exact h
  have h2 : sh.P = 1 + sh.Nr * sh.P := by
    have : sh.P - sh.Nr * sh.P = 1 := by rw [← h', Matrix.sub_mul, Matrix.one_mul]
    rw [← this]; abel
  have := congrFun (congrFun h2 a) b
  rwa [Matrix.add_apply, one_apply, Matrix.mul_apply] at this

/-- **Properties of `(1 − N)⁻¹`.** Upper unitriangular, entrywise nonnegative, and `≥ N`. -/
theorem inv_props : ∀ a : Fin k, (∀ b, 0 ≤ sh.P a b) ∧ (∀ b, b < a → sh.P a b = 0) ∧ sh.P a a = 1 ∧
    (∀ b, sh.Nr a b ≤ sh.P a b) := by
  intro a
  induction hm : k - a.val using Nat.strong_induction_on generalizing a with
  | _ m ih =>
    have IH : ∀ c : Fin k, a < c → (∀ b, 0 ≤ sh.P c b) ∧ (∀ b, b < c → sh.P c b = 0) ∧ sh.P c c = 1 ∧
        (∀ b, sh.Nr c b ≤ sh.P c b) := fun c hc =>
      ih (k - c.val) (by rw [← hm]; have := c.isLt; have := Fin.lt_def.1 hc; omega) c rfl
    -- only `c > a` contribute to the recursion
    have hsum : ∀ b, ∑ c, sh.Nr a c * sh.P c b = ∑ c ∈ Finset.univ.filter (fun c => a < c),
        sh.Nr a c * sh.P c b := by
      intro b
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs with hc
      · rfl
      · rw [sh.Nr_upper a c (not_lt.1 hc), zero_mul]
    have hnn : ∀ b, 0 ≤ ∑ c ∈ Finset.univ.filter (fun c => a < c), sh.Nr a c * sh.P c b := by
      intro b
      refine Finset.sum_nonneg fun c hc => mul_nonneg (sh.Nr_nonneg a c) ((IH c ?_).1 b)
      simpa using hc
    refine ⟨fun b => ?_, fun b hb => ?_, ?_, fun b => ?_⟩
    · rw [sh.P_rec, hsum]
      have := hnn b
      split_ifs <;> linarith
    · rw [sh.P_rec, hsum, if_neg (ne_of_gt hb)]
      rw [zero_add]
      refine Finset.sum_eq_zero fun c hc => ?_
      have hc' : a < c := by simpa using hc
      rw [(IH c hc').2.1 b (lt_trans hb hc'), mul_zero]
    · rw [sh.P_rec, hsum, if_pos rfl]
      have : ∑ c ∈ Finset.univ.filter (fun c => a < c), sh.Nr a c * sh.P c a = 0 := by
        refine Finset.sum_eq_zero fun c hc => ?_
        have hc' : a < c := by simpa using hc
        rw [(IH c hc').2.1 a hc', mul_zero]
      rw [this, add_zero]
    · by_cases hb : a < b
      · rw [sh.P_rec, hsum, if_neg (ne_of_lt hb)]
        have hterm : sh.Nr a b * sh.P b b ≤
            ∑ c ∈ Finset.univ.filter (fun c => a < c), sh.Nr a c * sh.P c b := by
          refine Finset.single_le_sum (f := fun c => sh.Nr a c * sh.P c b)
            (fun c hc => mul_nonneg (sh.Nr_nonneg a c) ((IH c (by simpa using hc)).1 b)) ?_
          simpa using hb
        rw [(IH b hb).2.2.1, mul_one] at hterm
        linarith
      · rw [sh.Nr_upper a b (not_lt.1 hb)]
        rw [sh.P_rec, hsum]
        have := hnn b
        split_ifs <;> linarith

lemma C_real_unit : IsUnit (sh.C.map (Int.cast : ℤ → ℝ)).det := by
  have : (sh.C.map (Int.cast : ℤ → ℝ)).det = (sh.C.det : ℝ) := by
    rw [show sh.C.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix sh.C from rfl,
      ← RingHom.map_det]; rfl
  rw [this]
  rcases Int.isUnit_iff.1 sh.C_unit with h | h <;> simp [h]

lemma jval_eq : jval U ψ v = jval U ψ sh.σ := by
  have h := jval_change U ψ sh.σ sh.C sh.C_real_unit
  rw [← sh.v_eq] at h; exact h

lemma bval_eq : bval U v = bval U sh.σ := by
  have h := bval_change U sh.σ sh.C sh.C_real_unit
  rw [← sh.v_eq] at h; exact h

include sh in
/-- **`J > 0`** (rule J is sound). -/
theorem jval_pos (hk : 0 < k) : 0 < jval U ψ v := by
  rw [sh.jval_eq]
  unfold jval
  change 0 < hts ψ sh.σ ⬝ᵥ (sh.P *ᵥ hts ψ sh.σ)
  have hd : ∀ a, 0 < hts ψ sh.σ a := fun a => by rw [hts_apply]; exact sh.ht_pos a
  have hge : ∀ a, hts ψ sh.σ a * hts ψ sh.σ a ≤ hts ψ sh.σ a * (sh.P *ᵥ hts ψ sh.σ) a := by
    intro a
    refine mul_le_mul_of_nonneg_left ?_ (hd a).le
    simp only [mulVec, dotProduct]
    have := Finset.single_le_sum (f := fun b => sh.P a b * hts ψ sh.σ b)
      (fun b _ => mul_nonneg ((sh.inv_props a).1 b) (hd b).le) (Finset.mem_univ a)
    simp only [(sh.inv_props a).2.2.1, one_mul] at this
    exact this
  have a0 : Fin k := ⟨0, hk⟩
  calc 0 < hts ψ sh.σ a0 * hts ψ sh.σ a0 := mul_pos (hd a0) (hd a0)
    _ ≤ ∑ a, hts ψ sh.σ a * hts ψ sh.σ a :=
        Finset.single_le_sum (f := fun a => hts ψ sh.σ a * hts ψ sh.σ a)
          (fun a _ => mul_self_nonneg _) (Finset.mem_univ a0)
    _ ≤ ∑ a, hts ψ sh.σ a * (sh.P *ᵥ hts ψ sh.σ) a := Finset.sum_le_sum fun a _ => hge a
    _ = hts ψ sh.σ ⬝ᵥ (sh.P *ᵥ hts ψ sh.σ) := rfl

/-- **`b ≥ Σ N_ab² ≥ 0`** (the `b < 0` clause is sound). -/
theorem bval_ge : ∑ a, ∑ b, sh.Nr a b ^ 2 ≤ bval U v := by
  rw [sh.bval_eq]
  unfold bval
  change ∑ a, ∑ b, sh.Nr a b ^ 2 ≤ (k : ℝ) - trace (sh.P * (gramR U sh.σ)ᵀ)
  rw [sh.gramR_eq, transpose_sub, transpose_one, Matrix.mul_sub, Matrix.mul_one, trace_sub]
  have htr : trace sh.P = k := by
    simp only [trace, diag, (fun a => (sh.inv_props a).2.2.1)]; simp
  rw [htr, sub_sub_cancel]
  simp only [trace, diag, Matrix.mul_apply, transpose_apply]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right ((sh.inv_props a).2.2.2 b) (sh.Nr_nonneg a b)

end Shadow

end QuiverMutation.UserImpl
