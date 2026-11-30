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

/-! ### Path shadow -/

/-- `m = ⌊√b⌋` bounds every entry of `N`. -/
lemma N_le_m (a b : Fin k) : sh.Nr a b ≤ (Nat.sqrt ⌊bval U v⌋.toNat : ℝ) := by
  have hb := sh.bval_ge
  have hsq : sh.Nr a b ^ 2 ≤ bval U v := by
    refine le_trans ?_ hb
    have h1 : sh.Nr a b ^ 2 ≤ ∑ b', sh.Nr a b' ^ 2 :=
      Finset.single_le_sum (f := fun b' => sh.Nr a b' ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
    have h2 : ∑ b', sh.Nr a b' ^ 2 ≤ ∑ a', ∑ b', sh.Nr a' b' ^ 2 :=
      Finset.single_le_sum (f := fun a' => ∑ b', sh.Nr a' b' ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    linarith
  have hN : sh.Nr a b = (sh.N a b : ℝ) := rfl
  rw [hN] at hsq ⊢
  have hNn := sh.N_nonneg a b
  have hz : (sh.N a b) ^ 2 ≤ ⌊bval U v⌋ := by
    rw [Int.le_floor]; push_cast; exact hsq
  have hz' : (sh.N a b).toNat ^ 2 ≤ ⌊bval U v⌋.toNat := by
    have : ((sh.N a b).toNat : ℤ) = sh.N a b := Int.toNat_of_nonneg hNn
    zify [Int.toNat_of_nonneg (le_trans (sq_nonneg _) hz)]
    rw [this]; exact hz
  have := Nat.le_sqrt'.2 hz'
  have hc : (sh.N a b : ℝ) = ((sh.N a b).toNat : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hNn]
  rw [hc]; exact_mod_cast this

/-- **Path counts**: `P_ab ≤ m(1+m)^{(b−a)−1}` for `a < b`, when every entry of `N` is `≤ m`. -/
lemma P_le_paths {m : ℝ} (hm0 : 0 ≤ m) (hm : ∀ a b, sh.Nr a b ≤ m) :
    ∀ a b : Fin k, a < b → sh.P a b ≤ m * (1 + m) ^ (b.val - a.val - 1) := by
  intro a b hab
  induction hd : b.val - a.val using Nat.strong_induction_on generalizing a with
  | _ d ih =>
    rw [sh.P_rec, if_neg (ne_of_lt hab), zero_add]
    -- split the sum: `c ≤ a` (zero), `c = b`, `a < c < b`, `c > b` (zero)
    have hsplit : ∑ c, sh.Nr a c * sh.P c b ≤
        m * 1 + ∑ c ∈ Finset.univ.filter (fun c => a < c ∧ c < b), m * (m * (1 + m) ^ (b.val - c.val - 1)) := by
      have hb1 : sh.P b b = 1 := (sh.inv_props b).2.2.1
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c => a < c ∧ c < b)]
      have hrest : ∑ c ∈ Finset.univ.filter (fun c => ¬ (a < c ∧ c < b)), sh.Nr a c * sh.P c b ≤ m * 1 := by
        rw [← Finset.sum_erase_add _ _ (show b ∈ Finset.univ.filter (fun c => ¬ (a < c ∧ c < b)) by simp)]
        have hz : ∑ c ∈ (Finset.univ.filter (fun c => ¬ (a < c ∧ c < b))).erase b,
            sh.Nr a c * sh.P c b = 0 := by
          refine Finset.sum_eq_zero fun c hc => ?_
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
            not_lt] at hc
          by_cases hac : a < c
          · have hcb : b < c := lt_of_le_of_ne (hc.2 hac) (Ne.symm hc.1)
            rw [(sh.inv_props c).2.1 b hcb, mul_zero]
          · rw [sh.Nr_upper a c (not_lt.1 hac), zero_mul]
        rw [hz, zero_add, hb1, mul_one, mul_one]; exact hm a b
      have hmid : ∑ c ∈ Finset.univ.filter (fun c => a < c ∧ c < b), sh.Nr a c * sh.P c b ≤
          ∑ c ∈ Finset.univ.filter (fun c => a < c ∧ c < b), m * (m * (1 + m) ^ (b.val - c.val - 1)) := by
        refine Finset.sum_le_sum fun c hc => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        have hlt : b.val - c.val < d := by
          have := Fin.lt_def.1 hc.1; have := Fin.lt_def.1 hc.2; omega
        have hPc := ih _ hlt c hc.2 rfl
        exact mul_le_mul (hm a c) hPc ((sh.inv_props c).1 b) hm0
      linarith
    refine le_trans hsplit ?_
    -- `m + Σ_{a<c<b} m·m(1+m)^{b-c-1} ≤ m(1+m)^{b-a-1}`: geometric sum over `j = b - c ∈ [1, d-1]`
    have hgeo : ∀ e : ℕ, m + ∑ j ∈ Finset.range e, m * (m * (1 + m) ^ j) = m * (1 + m) ^ e := by
      intro e
      induction e with
      | zero => simp
      | succ e ihe => rw [Finset.sum_range_succ, ← add_assoc, ihe]; ring
    have hinj : ∑ c ∈ Finset.univ.filter (fun c => a < c ∧ c < b), m * (m * (1 + m) ^ (b.val - c.val - 1)) ≤
        ∑ j ∈ Finset.range (b.val - a.val - 1), m * (m * (1 + m) ^ j) := by
      set F := Finset.univ.filter (fun c : Fin k => a < c ∧ c < b)
      set φ : Fin k → ℕ := fun c => b.val - c.val - 1
      have hφ : ∀ x ∈ F, ∀ y ∈ F, φ x = φ y → x = y := by
        intro x hx y hy he
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        have := Fin.lt_def.1 hx.2; have := Fin.lt_def.1 hy.2
        exact Fin.ext (by simp only [φ] at he; omega)
      rw [← Finset.sum_image (f := fun j => m * (m * (1 + m) ^ j)) hφ]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => by positivity)
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hj
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp only [Finset.mem_range, φ]
      have := Fin.lt_def.1 hc.1; have := Fin.lt_def.1 hc.2; omega
    have := hgeo (b.val - a.val - 1)
    rw [hd] at this hinj
    linarith

/-- `Σ_{a<b} x_a x_b = ½ Σ_{a≠b} x_a x_b`. -/
lemma sum_lt_eq_half (x : Fin k → ℝ) :
    ∑ a, ∑ b, (if a < b then x a * x b else 0) = (∑ a, ∑ b, (if a ≠ b then x a * x b else 0)) / 2 := by
  have hsplit : ∀ a b, (if a ≠ b then x a * x b else 0) =
      (if a < b then x a * x b else 0) + (if b < a then x a * x b else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, ne_of_lt h, not_lt.2 h.le]
    · simp
    · simp [h, ne_of_gt h, not_lt.2 h.le]
  have hswap : ∑ a, ∑ b, (if b < a then x a * x b else 0) = ∑ a, ∑ b, (if a < b then x a * x b else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  simp only [hsplit, Finset.sum_add_distrib, hswap]; ring

/-- A nonzero monomial of `det C`: `C (π i) i ≥ 1` for all `i`. -/
lemma exists_perm_C : ∃ π : Equiv.Perm (Fin k), ∀ i, 1 ≤ sh.C (π i) i := by
  have hdet : sh.C.det ≠ 0 := sh.C_unit.ne_zero
  rw [Matrix.det_apply] at hdet
  obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  refine ⟨π, fun i => ?_⟩
  have hprod : ∏ j, sh.C (π j) j ≠ 0 := by
    intro h; apply hπ; rw [h, smul_zero]
  have hi : sh.C (π i) i ≠ 0 := fun h => hprod (Finset.prod_eq_zero (Finset.mem_univ i) h)
  have := sh.C_nonneg (π i) i
  omega

include sh in
/-- **Path shadow is sound**: `J(v) ≤ Σh² + w Σ_{a<b} h_a h_b` with `w = m(1+m)^{k-2}`, `m = ⌊√b(v)⌋`. -/
theorem jval_le_psLhs : jval U ψ v ≤ psLhs ψ v (psW (bval U v) k) := by
  set m : ℝ := (Nat.sqrt ⌊bval U v⌋.toNat : ℝ)
  have hm0 : 0 ≤ m := by positivity
  set w := psW (bval U v) k
  have hw : w = m * (1 + m) ^ (k - 2) := rfl
  have hw0 : 0 ≤ w := psW_nonneg _ _
  set d := hts ψ sh.σ
  have hd : ∀ a, 0 < d a := fun a => by simp only [d]; rw [hts_apply]; exact sh.ht_pos a
  -- `P_ab ≤ w` above the diagonal
  have hPw : ∀ a b : Fin k, a < b → sh.P a b ≤ w := by
    intro a b hab
    refine (sh.P_le_paths hm0 sh.N_le_m a b hab).trans ?_
    rw [hw]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) ?_) hm0
    have := b.isLt; have := Fin.lt_def.1 hab; omega
  -- step 1: `J(σ) ≤ Σ d² + w Σ_{a<b} d_a d_b`
  have hJσ : jval U ψ sh.σ ≤ ∑ a, d a ^ 2 + w * ∑ a, ∑ b, (if a < b then d a * d b else 0) := by
    unfold jval
    change d ⬝ᵥ (sh.P *ᵥ d) ≤ _
    simp only [dotProduct, mulVec, Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have hsq : d a ^ 2 = ∑ b, (if a = b then d a * d b else 0) := by
      rw [Finset.sum_ite_eq]; simp [sq]
    rw [hsq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    rcases lt_trichotomy a b with h | rfl | h
    · rw [if_neg (ne_of_lt h), if_pos h, zero_add]
      have := hPw a b h
      have hab := mul_pos (hd a) (hd b)
      nlinarith
    · rw [if_pos rfl, if_neg (lt_irrefl a), (sh.inv_props a).2.2.1]; ring_nf; rfl
    · rw [if_neg (ne_of_gt h), if_neg (not_lt.2 h.le), (sh.inv_props a).2.1 b h]; simp
  -- step 2: heights of `v` dominate those of `σ` through a permutation
  have hhv : hts ψ v = sh.C.map (Int.cast : ℤ → ℝ) *ᵥ d := by
    have := hts_change ψ sh.σ sh.C; rw [← sh.v_eq] at this; exact this
  obtain ⟨π, hπ⟩ := sh.exists_perm_C
  have hdh : ∀ i, d i ≤ hts ψ v (π i) := by
    intro i
    rw [hhv]
    simp only [mulVec, dotProduct, map_apply]
    have := Finset.single_le_sum (f := fun b => (sh.C (π i) b : ℝ) * d b)
      (fun b _ => mul_nonneg (by exact_mod_cast sh.C_nonneg (π i) b) (hd b).le) (Finset.mem_univ i)
    have h1 : (1 : ℝ) ≤ sh.C (π i) i := by exact_mod_cast hπ i
    nlinarith [hd i]
  set h := hts ψ v
  have hdpos : ∀ i, 0 ≤ d i := fun i => (hd i).le
  have hsq : ∑ a, d a ^ 2 ≤ ∑ a, h a ^ 2 := by
    calc ∑ a, d a ^ 2 ≤ ∑ a, h (π a) ^ 2 :=
          Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (hdpos a) (hdh a) 2
      _ = ∑ a, h a ^ 2 := Equiv.sum_comp π (fun a => h a ^ 2)
  have hcross : ∑ a, ∑ b, (if a < b then d a * d b else 0) ≤
      ∑ a, ∑ b, (if a < b then h a * h b else 0) := by
    rw [sum_lt_eq_half, sum_lt_eq_half]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    calc ∑ a, ∑ b, (if a ≠ b then d a * d b else 0)
        ≤ ∑ a, ∑ b, (if a ≠ b then h (π a) * h (π b) else 0) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          split_ifs
          · exact mul_le_mul (hdh a) (hdh b) (hdpos b) ((hdpos a).trans (hdh a))
          · exact le_rfl
      _ = ∑ a, ∑ b, (if a ≠ b then h a * h b else 0) := by
          rw [← Equiv.sum_comp π (fun a => ∑ b, (if a ≠ b then h a * h b else 0))]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Equiv.sum_comp π (fun b => if π a ≠ b then h (π a) * h b else 0)]
          simp only [π.injective.ne_iff]
  calc jval U ψ v = jval U ψ sh.σ := sh.jval_eq
    _ ≤ ∑ a, d a ^ 2 + w * ∑ a, ∑ b, (if a < b then d a * d b else 0) := hJσ
    _ ≤ ∑ a, h a ^ 2 + w * ∑ a, ∑ b, (if a < b then h a * h b else 0) := by
        have := mul_le_mul_of_nonneg_left hcross hw0; linarith
    _ = psLhs ψ v w := rfl

end Shadow

/-- **The prefix rules are silent at a family all of whose subsets have obtuse shadows.** Combined with
Statement S (WP3) this discharges the `hprefix` hypothesis of `allRules_contra`. -/
theorem prefix_silent_of_shadow {U : Mat n} {ψ : Fin n → ℝ} {C : Fin n → Vec n}
    (hsh : ∀ S : Finset (Fin n), Nonempty (Shadow U ψ (subFam C S rfl))) :
    ¬ JFires U ψ C ∧ ¬ BFires U ψ C ∧ ¬ PSFires U ψ C := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨S, -, hne, hJ⟩
    obtain ⟨sh⟩ := hsh S
    exact absurd hJ (not_le.2 (sh.jval_pos (Finset.card_pos.2 hne)))
  · rintro ⟨S, -, hb⟩
    obtain ⟨sh⟩ := hsh S
    have h1 := sh.bval_ge
    have h2 : 0 ≤ ∑ a, ∑ b, sh.Nr a b ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · rintro ⟨S, -, -, -, hps⟩
    obtain ⟨sh⟩ := hsh S
    exact absurd hps (not_lt.2 sh.jval_le_psLhs)

end QuiverMutation.UserImpl
