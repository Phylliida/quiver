import QuiverMutation.ExactOracle

/-!
# The cost of the exact oracle on small vectors

`mkOracle` charges `signCost` of the query polynomial: `G_v` for a sign of `ψ(v)`, and
`G_x G_y − 2 G_a G_b` for the thick test. The charge grows with the length and the `ℓ¹`-norm of the
polynomial (`signCost_le`), and both are controlled by the entries of the query vectors:
* `Gv_length`, `Gv_lnorm`: `G_v` has length `≤ 2N + 1` and norm `≤ W = 2·len·n·V·β` for `|v_a| ≤ V` and
  adjugate data with entries `≤ β`;
* `Gquad_length`, `Gquad_lnorm`: length `≤ 4N + 2` and norm `≤ 3W²`;
* `cost_lin_le`, `cost_quad_le`: every query of `mkOracle` on vectors with entries `≤ V` costs at most
  `oracleCost = signCostB … (4N + 2) (3W²)`.
-/

namespace QuiverMutation

namespace Exact

/-! ### Sizes of list polynomials -/

lemma lnorm_cons (a : ℤ) (l : List ℤ) : lnorm (a :: l) = |a| + lnorm l := by
  simp [lnorm]

lemma lnorm_nonneg (l : List ℤ) : 0 ≤ lnorm l := by
  induction l with
  | nil => simp [lnorm]
  | cons a l ih => rw [lnorm_cons]; positivity

lemma length_add : ∀ l m : List ℤ, (LP.add l m).length = max l.length m.length
  | [], m => by simp [LP.add]
  | a :: l, [] => by simp [LP.add]
  | a :: l, b :: m => by simp [LP.add, length_add l m, Nat.succ_max_succ]

lemma lnorm_add : ∀ l m : List ℤ, lnorm (LP.add l m) ≤ lnorm l + lnorm m
  | [], m => by simp [LP.add, lnorm]
  | a :: l, [] => by simp [LP.add, lnorm]
  | a :: l, b :: m => by
    simp only [LP.add, lnorm_cons]
    have := lnorm_add l m
    have := abs_add_le a b
    linarith

lemma length_scale (c : ℤ) (l : List ℤ) : (LP.scale c l).length = l.length := by simp [LP.scale]

lemma lnorm_scale (c : ℤ) : ∀ l : List ℤ, lnorm (LP.scale c l) = |c| * lnorm l
  | [] => by simp [LP.scale, lnorm]
  | a :: l => by
    have := lnorm_scale c l
    simp only [LP.scale, List.map_cons, lnorm_cons] at this ⊢
    rw [this, abs_mul]; ring

lemma length_mul : ∀ l m : List ℤ, (LP.mul l m).length ≤ l.length + m.length
  | [], m => by simp [LP.mul]
  | a :: l, m => by
    simp only [LP.mul, length_add, length_scale, List.length_cons]
    have := length_mul l m
    omega

lemma lnorm_mul : ∀ l m : List ℤ, lnorm (LP.mul l m) ≤ lnorm l * lnorm m
  | [], m => by simp [LP.mul, lnorm]
  | a :: l, m => by
    simp only [LP.mul]
    have h1 := lnorm_add (LP.scale a m) (0 :: LP.mul l m)
    have h2 := lnorm_mul l m
    rw [lnorm_scale, lnorm_cons, abs_zero, zero_add] at h1
    rw [lnorm_cons]
    nlinarith [lnorm_nonneg m]

lemma length_mono (e : ℕ) (c : ℤ) : (mono e c).length = e + 1 := by simp [mono]

lemma lnorm_mono (e : ℕ) (c : ℤ) : lnorm (mono e c) = |c| := by
  simp [mono, lnorm, List.map_replicate, List.sum_replicate]

lemma length_sumL (F : ℕ → List ℤ) {ℓ : ℕ} : ∀ m, (∀ k < m, (F k).length ≤ ℓ) → (sumL F m).length ≤ ℓ
  | 0, _ => by simp [sumL]
  | m + 1, h => by
    simp only [sumL, length_add]
    exact max_le (h m (by omega)) (length_sumL F m fun k hk => h k (by omega))

lemma lnorm_sumL (F : ℕ → List ℤ) : ∀ m, lnorm (sumL F m) ≤ ∑ k ∈ Finset.range m, lnorm (F k)
  | 0 => by simp [sumL, lnorm]
  | m + 1 => by
    simp only [sumL]
    rw [Finset.sum_range_succ]
    have := lnorm_add (F m) (sumL F m)
    have := lnorm_sumL F m
    linarith

/-! ### The query polynomials -/

variable {n : ℕ}

lemma Gv_length (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ) (v : Fin n → ℤ) :
    (Gv Bs rp rm ε q j v).length ≤ 2 * Nsh Bs.length q j + 1 := by
  unfold Gv
  refine length_sumL _ _ fun k hk => ?_
  rw [length_add, length_mono, length_mono]
  have : q * k ≤ q * (Bs.length - 1) := Nat.mul_le_mul_left q (by omega)
  unfold Nsh
  omega

lemma wt_abs_le (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (r : Fin n) {V β : ℕ} {v : Fin n → ℤ}
    (hv : ∀ a, |v a| ≤ V) (hB : ∀ k a, |(Bs.getD k 0) r a| ≤ β) (k : ℕ) :
    |wt Bs r v k| ≤ (n * V * β : ℕ) := by
  unfold wt
  calc |∑ a, v a * (Bs.getD k 0) r a| ≤ ∑ a, |v a * (Bs.getD k 0) r a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin n, (V * β : ℤ) := Finset.sum_le_sum fun a _ => by
        rw [abs_mul]; exact mul_le_mul (hv a) (hB k a) (abs_nonneg _) (by positivity)
    _ = (n * V * β : ℕ) := by simp [Finset.sum_const, Finset.card_univ]; ring

/-- The norm bound for `G_v`. -/
def gW (len n V β : ℕ) : ℕ := 2 * len * (n * V * β)

lemma Gv_lnorm (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ) {V β : ℕ} {v : Fin n → ℤ}
    (hv : ∀ a, |v a| ≤ V) (hB : ∀ k r a, |(Bs.getD k 0) r a| ≤ β) (hε : |ε| ≤ 1) :
    lnorm (Gv Bs rp rm ε q j v) ≤ (gW Bs.length n V β : ℤ) := by
  unfold Gv gW
  refine (lnorm_sumL _ _).trans ?_
  calc ∑ k ∈ Finset.range Bs.length, lnorm (LP.add (mono (Nsh Bs.length q j + (q * k + j)) (wt Bs rp v k))
          (mono (Nsh Bs.length q j - (q * k + j)) (ε * wt Bs rm v k)))
      ≤ ∑ _k ∈ Finset.range Bs.length, (2 * (n * V * β : ℕ) : ℤ) := Finset.sum_le_sum fun k _ => by
        refine (lnorm_add _ _).trans ?_
        rw [lnorm_mono, lnorm_mono, abs_mul]
        have h1 := wt_abs_le Bs rp hv (fun k a => hB k rp a) k
        have h2 := wt_abs_le Bs rm hv (fun k a => hB k rm a) k
        have h3 : |ε| * |wt Bs rm v k| ≤ |wt Bs rm v k| := by
          nlinarith [abs_nonneg (wt Bs rm v k), abs_nonneg ε]
        linarith
    _ = ((2 * Bs.length * (n * V * β) : ℕ) : ℤ) := by simp [Finset.sum_const]; ring

lemma Gquad_length (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ) (x y a b : Fin n → ℤ) :
    (Gquad Bs rp rm ε q j x y a b).length ≤ 4 * Nsh Bs.length q j + 2 := by
  unfold Gquad
  rw [length_add, length_scale]
  have h1 := (length_mul (Gv Bs rp rm ε q j x) (Gv Bs rp rm ε q j y)).trans
    (add_le_add (Gv_length Bs rp rm ε q j x) (Gv_length Bs rp rm ε q j y))
  have h2 := (length_mul (Gv Bs rp rm ε q j a) (Gv Bs rp rm ε q j b)).trans
    (add_le_add (Gv_length Bs rp rm ε q j a) (Gv_length Bs rp rm ε q j b))
  omega

lemma Gquad_lnorm (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ) {V β : ℕ}
    {x y a b : Fin n → ℤ} (hx : ∀ i, |x i| ≤ V) (hy : ∀ i, |y i| ≤ V) (ha : ∀ i, |a i| ≤ V)
    (hb : ∀ i, |b i| ≤ V) (hB : ∀ k r a, |(Bs.getD k 0) r a| ≤ β) (hε : |ε| ≤ 1) :
    lnorm (Gquad Bs rp rm ε q j x y a b) ≤ 3 * (gW Bs.length n V β : ℤ) ^ 2 := by
  unfold Gquad
  have hx' := Gv_lnorm Bs rp rm ε q j hx hB hε
  have hy' := Gv_lnorm Bs rp rm ε q j hy hB hε
  have ha' := Gv_lnorm Bs rp rm ε q j ha hB hε
  have hb' := Gv_lnorm Bs rp rm ε q j hb hB hε
  have h1 := (lnorm_mul (Gv Bs rp rm ε q j x) (Gv Bs rp rm ε q j y)).trans
    (mul_le_mul hx' hy' (lnorm_nonneg _) (by positivity))
  have h2 := (lnorm_mul (Gv Bs rp rm ε q j a) (Gv Bs rp rm ε q j b)).trans
    (mul_le_mul ha' hb' (lnorm_nonneg _) (by positivity))
  refine (lnorm_add _ _).trans ?_
  rw [lnorm_scale]
  norm_num
  push_cast at h1 h2 ⊢
  nlinarith

/-! ### The charge is monotone -/

/-- `signCost` with the length and the norm of the query polynomial replaced by bounds `ℓ`, `λ`. -/
def signCostB (d q : ℕ) (S lo hi : ℚ) (m ℓ lam : ℕ) : ℕ :=
  let X : ℚ := (lam : ℚ) * S ^ ℓ
  let k := Nat.size ((⌈(hi - lo) * 4 * ℓ * (X * X ^ m)⌉).toNat) + 1
  let b := k + Nat.size ((⌈S⌉).toNat) + Nat.size lam + 2
  (k + 1) * (d + 2) ^ 2 * (q * (d + 1) * b) ^ 2 + (ℓ + 1) ^ 2 * (ℓ * b) ^ 2

lemma size_mono {a b : ℕ} (h : a ≤ b) : Nat.size a ≤ Nat.size b := Nat.size_le_size h

lemma signCost_le (d q : ℕ) {S lo hi : ℚ} (m : ℕ) (G : List ℤ) {ℓ lam : ℕ} (hS : 1 ≤ S) (hlh : lo ≤ hi)
    (hℓ : G.length ≤ ℓ) (hlam : lnorm G ≤ lam) : signCost d q S lo hi m G ≤ signCostB d q S lo hi m ℓ lam := by
  have hl0 := lnorm_nonneg G
  have hX : (lnorm G : ℚ) * S ^ G.length ≤ (lam : ℚ) * S ^ ℓ := by
    have h1 : (lnorm G : ℚ) ≤ lam := by exact_mod_cast hlam
    have h2 : S ^ G.length ≤ S ^ ℓ := pow_le_pow_right₀ hS hℓ
    have h3 : (0 : ℚ) ≤ lnorm G := by exact_mod_cast hl0
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hX0 : (0 : ℚ) ≤ (lnorm G : ℚ) * S ^ G.length := by
    have : (0 : ℚ) ≤ lnorm G := by exact_mod_cast hl0
    positivity
  set X := (lnorm G : ℚ) * S ^ G.length
  set X' := (lam : ℚ) * S ^ ℓ
  have hdiv : X / (1 / X ^ m) = X * X ^ m := by rw [one_div, div_inv_eq_mul]
  have hk : Nat.size ((⌈(hi - lo) * 4 * G.length * X / (1 / X ^ m)⌉).toNat) ≤
      Nat.size ((⌈(hi - lo) * 4 * ℓ * (X' * X' ^ m)⌉).toNat) := by
    apply size_mono
    apply Int.toNat_le_toNat
    apply Int.ceil_mono
    rw [mul_div_assoc, hdiv]
    have hℓq : (G.length : ℚ) ≤ ℓ := by exact_mod_cast hℓ
    have hXm : X * X ^ m ≤ X' * X' ^ m :=
      mul_le_mul hX (pow_le_pow_left₀ hX0 hX m) (by positivity) (hX0.trans hX)
    have hhl : (0 : ℚ) ≤ hi - lo := by linarith
    have : (hi - lo) * 4 * G.length ≤ (hi - lo) * 4 * ℓ := by
      apply mul_le_mul_of_nonneg_left hℓq; positivity
    calc (hi - lo) * 4 * G.length * (X * X ^ m) ≤ (hi - lo) * 4 * ℓ * (X * X ^ m) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ (hi - lo) * 4 * ℓ * (X' * X' ^ m) := mul_le_mul_of_nonneg_left hXm (by positivity)
  have hsz : Nat.size (lnorm G).toNat ≤ Nat.size lam := size_mono (by omega)
  unfold signCost signCostB
  simp only
  set k1 := Nat.size ((⌈(hi - lo) * 4 * G.length * X / (1 / X ^ m)⌉).toNat)
  set k2 := Nat.size ((⌈(hi - lo) * 4 * ℓ * (X' * X' ^ m)⌉).toNat)
  gcongr

/-! ### The oracle charge on small vectors -/

/-- **The charge of one query of `mkOracle`** on vectors with entries `≤ V`, for adjugate data with entries
`≤ β`. -/
def oracleCost (d q : ℕ) (S lo hi : ℚ) (n len j V β : ℕ) : ℕ :=
  signCostB d q S lo hi (q * n - 1) (4 * Nsh len q j + 2) (3 * gW len n V β ^ 2)

lemma cost_lin_le (d q : ℕ) {S lo hi : ℚ} (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ)
    (j : ℕ) {V β : ℕ} (hS : 1 ≤ S) (hlh : lo ≤ hi) (hB : ∀ k r a, |(Bs.getD k 0) r a| ≤ β) (hε : |ε| ≤ 1)
    {v : Fin n → ℤ}
    (hv : ∀ a, |v a| ≤ V) :
    signCost d q S lo hi (q * n - 1) (Gv Bs rp rm ε q j v) ≤ oracleCost d q S lo hi n Bs.length j V β := by
  refine signCost_le d q _ _ hS hlh ((Gv_length Bs rp rm ε q j v).trans (by omega)) ?_
  have h := Gv_lnorm Bs rp rm ε q j hv hB hε
  have hW : (gW Bs.length n V β : ℤ) ≤ 3 * gW Bs.length n V β ^ 2 := by
    rcases Nat.eq_zero_or_pos (gW Bs.length n V β) with h0 | h0
    · simp [h0]
    · have : (1 : ℤ) ≤ gW Bs.length n V β := by exact_mod_cast h0
      nlinarith
  push_cast
  linarith

lemma cost_quad_le (d q : ℕ) {S lo hi : ℚ} (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ)
    (j : ℕ) {V β : ℕ} (hS : 1 ≤ S) (hlh : lo ≤ hi) (hB : ∀ k r a, |(Bs.getD k 0) r a| ≤ β) (hε : |ε| ≤ 1)
    {x y a b : Fin n → ℤ}
    (hx : ∀ i, |x i| ≤ V) (hy : ∀ i, |y i| ≤ V) (ha : ∀ i, |a i| ≤ V) (hb : ∀ i, |b i| ≤ V) :
    signCost d q S lo hi (q * n - 1) (Gquad Bs rp rm ε q j x y a b) ≤ oracleCost d q S lo hi n Bs.length j V β := by
  refine signCost_le d q _ _ hS hlh (Gquad_length Bs rp rm ε q j x y a b) ?_
  have := Gquad_lnorm Bs rp rm ε q j hx hy ha hb hB hε
  push_cast
  exact this

end Exact

end QuiverMutation
