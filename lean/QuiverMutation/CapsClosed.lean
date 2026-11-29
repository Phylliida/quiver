import QuiverMutation.AccelCaps
import QuiverMutation.PsiLink
import QuiverMutation.Grid
import QuiverMutation.SmallSeed

/-!
# The closed-form cap at the good grid value

At the functional `ψ = σ ψ_j` of the algorithm (`Exact.psiF`, signs and constants from `psiF_phiU`) and a
grid index `j ≤ 2n` (`exists_good_grid`, `t^{2n+1} = ρ`), the hypothesis `hBn` of `Accel.caps_height` holds
with the explicit natural number `Bn = BnC n βin`, where `βin` bounds the entries of the order frame `U`
(the companion of the input exchange matrix at the selected order).

The ingredients, with `Λ = n(1+βin)ⁿ` and `cC = n! (Λ + (1+βin)ⁿ + 1)ⁿ`:
* `Φ_in = c_{Q'}` for `Q' = quiverOfGram U` (weights `≤ βin`): every eigenvalue has modulus `≤ Λ`
  (`cox_eigenvalue_le`), so `1 < ρ ≤ Λ`; and `ρ - 1 ≥ (Λ+1)^{1-n}` (`rho_sub_one_ge`), so
  `log ρ ≥ 1/(Λ (Λ+1)^{n-1})`.
* the adjugate rows `λ₊(e_a) = adj(ρI - Φ_in)_{r₊a}`, `λ₋(e_a) = adj(ρ⁻¹I - Φ_in)_{r₋a}` are rank-one
  multiples of `ℓ^±(L e_a)`, nonzero since `L e_a` is a real root (`pq_ne_zero`); so Liouville
  (`adjVal_lower`) and the entry bound (`norm_adjVal_le`) give `cC^{1-n} ≤ |λ±(e_a)| ≤ cC`.
* the wall ratio is `|λ₋(e_a)| / (s² |λ₊(e_a)|)` (`Accel.r_eq`) with `1 ≤ s = t^j ≤ ρ ≤ Λ`.
* the adjugate ratio is `≤ Kc n βin` (`Accel.K_transport`).
* the seed weights are `≤ wT n βin` (`sum_sq_le_trace`, Lemma `candidate`).

Main results:
* `Caps.caps_closed`: for every sign/constant choice satisfying the conclusion of `psiF_phiU` and every
  `j ≤ 2n`, all the hypotheses `hβ, hne, hK, hr, hBn` of `caps_height` hold, with `Bn = BnC n βin`.
* `Caps.caps_closed_height`: the conclusion of `caps_height` at the good grid value.
* `Caps.size_BnC`: `Nat.size (BnC n βin) ≤ 103 (n+1)⁵ (size βin + 1)`.
-/

namespace QuiverMutation

open Matrix Polynomial Kac

variable {n : ℕ}

namespace Caps

/-! ### The closed form -/

/-- `Λ = n (1 + β)ⁿ`, the eigenvalue bound. -/
def LamN (n β : ℕ) : ℕ := n * (1 + β) ^ n

/-- **The closed-form cap.** -/
def BnC (n β : ℕ) : ℕ :=
  (KcN n β + 1) * (LamN n β * LamN n β * cCN n β ^ n + cCN n β ^ n + 2) *
    (2 * (2 * n + 1) * LamN n β * (LamN n β + 1) ^ (n - 1)) * (KgInvN n (wT n (wT n β)) + 1)

/-! ### Elementary facts -/

lemma inv_sqrt_le' (x : ℝ) (hx : 0 < x) : 1 / Real.sqrt x ≤ 1 / x + 1 := by
  have hs := Real.sqrt_pos.2 hx
  have hs2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  rw [div_le_iff₀ hs]
  have e : (1 / x + 1) * Real.sqrt x = (Real.sqrt x + x * Real.sqrt x) / x := by field_simp
  rw [e, le_div_iff₀ hx]
  nlinarith [sq_nonneg (Real.sqrt x - 1)]

lemma quiverOfGram_abs_le {U : Mat n} {β : ℕ} (hβ : ∀ i j, |U i j| ≤ β) (i j : Fin n) :
    |quiverOfGram U i j| ≤ β := by
  unfold quiverOfGram
  split_ifs
  · rw [abs_neg]; exact hβ i j
  · exact hβ j i
  · rw [abs_zero]; positivity

/-- An eigenvalue of `toReal M` is a complex root of the characteristic polynomial of `M`. -/
lemma isRoot_of_eig {M : Mat n} {μ : ℝ} {y : Fin n → ℝ} (hy : toReal M *ᵥ y = μ • y) (hy0 : y ≠ 0) :
    (M.charpoly.map (algebraMap ℤ ℂ)).IsRoot (μ : ℂ) := by
  have hr : (toReal M).charpoly.IsRoot μ := by
    rw [IsRoot, Matrix.eval_charpoly]
    apply Matrix.exists_mulVec_eq_zero_iff.1
    refine ⟨y, hy0, ?_⟩
    have : (scalar (Fin n) μ) *ᵥ y = μ • y := by
      ext i; simp [Matrix.scalar_apply, mulVec_diagonal]
    rw [sub_mulVec, this, hy, sub_self]
  rw [show toReal M = M.map (Int.castRingHom ℝ) from rfl, Matrix.charpoly_map, IsRoot,
    eval_map] at hr
  rw [IsRoot, eval_map, algebraMap_int_eq]
  have := congrArg Complex.ofRealHom hr
  rw [map_zero, hom_eval₂] at this
  simpa using this

/-! ### Adjugate entries at an eigenvalue: the two-sided bound -/

/-- **Two-sided bound for an adjugate entry.** For a quiver `Q` with weights `≤ β`, `c = c_Q`, and an
eigenvalue `μ` of `c`, every entry of `adj(μI - c)` is at most `cC n β`, and a nonzero entry is at least
`cC n β ^ (1 - n)` (Liouville). -/
lemma adj_entry_bounds {Q : Mat n} {β : ℕ} (hβ : ∀ i j, |Q i j| ≤ β) {μ : ℝ}
    (hμ : ((reflProd (companion Q + (companion Q)ᵀ) simple).charpoly.map (algebraMap ℤ ℂ)).IsRoot (μ : ℂ))
    (r a : Fin n) :
    |adjugate (scalar (Fin n) μ - toReal (reflProd (companion Q + (companion Q)ᵀ) simple)) r a| ≤ cC n β ∧
    (adjugate (scalar (Fin n) μ - toReal (reflProd (companion Q + (companion Q)ᵀ) simple)) r a ≠ 0 →
      1 ≤ |adjugate (scalar (Fin n) μ - toReal (reflProd (companion Q + (companion Q)ᵀ) simple)) r a| *
        cC n β ^ (n - 1)) := by
  set c := reflProd (companion Q + (companion Q)ᵀ) simple
  have htoR : c.map (algebraMap ℤ ℝ) = toReal c := by rw [algebraMap_int_eq]; rfl
  have hΛ : ∀ l : ℂ, (c.charpoly.map (algebraMap ℤ ℂ)).IsRoot l → ‖l‖ ≤ n * (1 + β) ^ n := by
    intro l hl
    have hne : c.charpoly.map (algebraMap ℤ ℂ) ≠ 0 := ((Matrix.charpoly_monic c).map _).ne_zero
    have := cox_eigenvalue_le hβ (z := l) ((mem_roots hne).2 hl)
    exact_mod_cast this
  have hA : ∀ i j, (|c i j| : ℝ) ≤ (1 + β) ^ n := by
    intro i j; exact_mod_cast cox_abs_le hβ i j
  have hc1 : (1 : ℝ) ≤ cBound n β := one_le_cBound n β
  have hcz : ‖(μ : ℂ)‖ + (1 + β) ^ n ≤ cBound n β := by
    unfold cBound; have := hΛ _ hμ; linarith
  set W : Matrix (Fin n) (Fin n) ℤ := fun i j => if i = r then (if j = a then 1 else 0) else 0
  have hN : (∑ i, ∑ j, (W i j : ℝ) * adjugate (scalar (Fin n) μ - c.map (algebraMap ℤ ℝ)) i j) =
      adjugate (scalar (Fin n) μ - toReal c) r a := by
    rw [htoR, Finset.sum_eq_single r, Finset.sum_eq_single a]
    · simp [W]
    · intro j _ hj; simp [W, hj]
    · simp
    · intro i _ hi; simp [W, hi]
    · simp
  have hW1 : (∑ i, ∑ j, (|W i j| : ℝ)) = 1 := by
    rw [Finset.sum_eq_single r, Finset.sum_eq_single a]
    · simp [W]
    · intro j _ hj; simp [W, hj]
    · simp
    · intro i _ hi; simp [W, hi]
    · simp
  have hcC1 : 1 ≤ cC n β := by
    unfold cC
    have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
    have h2 : (1 : ℝ) ≤ cBound n β ^ n := one_le_pow₀ hc1
    nlinarith
  constructor
  · have hup := norm_adjVal_le c W (z := (μ : ℂ)) hc1 hA hcz
    rw [adjVal_ofReal, hN, Complex.norm_real, Real.norm_eq_abs, hW1, one_mul] at hup
    exact hup
  · intro h0
    have hlow := adjVal_lower c W hμ (by rw [adjVal_ofReal, hN]; exact_mod_cast h0) hΛ
      (by positivity) hA
    rw [adjVal_ofReal, hN, Complex.norm_real, Real.norm_eq_abs, hW1, one_mul] at hlow
    have e : max 1 ((n.factorial : ℝ) * ((n : ℝ) * (1 + β) ^ n + (1 + β) ^ n + 1) ^ n) = cC n β := by
      exact max_eq_right hcC1
    rw [e] at hlow
    exact hlow

/-! ### Linear-algebra facts in the input frame -/

lemma ev_mulVec_expand (ℓ : Fin n → ℝ) (L : Mat n) (v : Vec n) :
    ev ℓ (L *ᵥ v) = ∑ a, ev ℓ (L *ᵥ simple a) * v a := by
  have hs : ∀ a, ev ℓ (L *ᵥ simple a) = ∑ i, ℓ i * (L i a : ℝ) := fun a => by
    simp [ev, mulVec, dotProduct, simple, Pi.single_apply]
  simp only [hs]
  simp only [ev, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

/-- The algorithm's functional splits as `ψ_j = t^j λ₊ + ε t^{-j} λ₋` with the adjugate rows
`λ₊ = adj(ρI - Φ_in)_{r₊ ·}`, `λ₋ = adj(ρ⁻¹I - Φ_in)_{r₋ ·}`. -/
lemma psiF_split {U : Mat n} {Bs : List (Matrix (Fin n) (Fin n) ℤ)}
    (hBs : ∀ (μ : ℝ) (i k : Fin n), adjugate (scalar (Fin n) μ - toReal (reflProd (U + Uᵀ) simple)) i k =
      ∑ m ∈ Finset.range Bs.length, ((Bs.getD m 0) i k : ℝ) * μ ^ m)
    {q : ℕ} {t ρ : ℝ} (htq : t ^ q = ρ) (rp rm : Fin n) (ε : ℤ) (j : ℕ) (a : Fin n) :
    Exact.psiF Bs rp rm ε q j t a =
      t ^ j * adjugate (scalar (Fin n) ρ - toReal (reflProd (U + Uᵀ) simple)) rp a +
        ε * (t ^ j)⁻¹ * adjugate (scalar (Fin n) ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm a := by
  rw [hBs, hBs]
  unfold Exact.psiF
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 : t ^ (q * m + j) = t ^ j * ρ ^ m := by rw [pow_add, pow_mul, htq, mul_comm]
  rw [h1, mul_inv, inv_pow]
  ring

/-! ### The size of `BnC`

`Bd n s X c k` says `X ≤ 2^(c (n+1)^k (s+1))`. Products add the `c`'s, sums add them plus one, and an
`m`-th power with `m ≤ n + 1` raises `k` by one. Starting from `1 + βin ≤ 2^(size βin)`, every factor of
`BnC` is tracked; the result is `BnC n βin ≤ 2^(102 (n+1)⁵ (size βin + 1))`. -/

/-- `X ≤ 2^(c (n+1)^k (s+1))`. -/
def Bd (n s X c k : ℕ) : Prop := X ≤ 2 ^ (c * ((n + 1) ^ k * (s + 1)))

namespace Bd

variable {s X Y c c' k k' : ℕ}

lemma one_le_M (n s k : ℕ) : 1 ≤ (n + 1) ^ k * (s + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)

lemma mono (h : Bd n s X c k) (hc : c ≤ c') (hk : k ≤ k') : Bd n s X c' k' := by
  unfold Bd at *
  refine h.trans (Nat.pow_le_pow_right two_pos ?_)
  have : (n + 1) ^ k ≤ (n + 1) ^ k' := Nat.pow_le_pow_right (Nat.succ_pos n) hk
  exact Nat.mul_le_mul hc (Nat.mul_le_mul this le_rfl)

lemma mul (ha : Bd n s X c k) (hb : Bd n s Y c' k) : Bd n s (X * Y) (c + c') k := by
  unfold Bd at *
  calc X * Y ≤ 2 ^ (c * ((n + 1) ^ k * (s + 1))) * 2 ^ (c' * ((n + 1) ^ k * (s + 1))) :=
        Nat.mul_le_mul ha hb
    _ = 2 ^ ((c + c') * ((n + 1) ^ k * (s + 1))) := by rw [← pow_add, add_mul]

lemma add (ha : Bd n s X c k) (hb : Bd n s Y c' k) : Bd n s (X + Y) (c + c' + 1) k := by
  unfold Bd at *
  have hM := one_le_M n s k
  set M := (n + 1) ^ k * (s + 1)
  have h1 : 2 ^ (c * M) ≤ 2 ^ (c * M + c' * M) := Nat.pow_le_pow_right two_pos (by omega)
  have h2 : 2 ^ (c' * M) ≤ 2 ^ (c * M + c' * M) := Nat.pow_le_pow_right two_pos (by omega)
  calc X + Y ≤ 2 ^ (c * M + c' * M) + 2 ^ (c * M + c' * M) := Nat.add_le_add (ha.trans h1) (hb.trans h2)
    _ = 2 ^ (c * M + c' * M + 1) := by ring
    _ ≤ 2 ^ ((c + c' + 1) * M) := Nat.pow_le_pow_right two_pos (by nlinarith)

lemma pow (ha : Bd n s X c k) {m : ℕ} (hm : m ≤ n + 1) : Bd n s (X ^ m) c (k + 1) := by
  unfold Bd at *
  calc X ^ m ≤ (2 ^ (c * ((n + 1) ^ k * (s + 1)))) ^ m := Nat.pow_le_pow_left ha m
    _ = 2 ^ (c * ((n + 1) ^ k * (s + 1)) * m) := by rw [← pow_mul]
    _ ≤ 2 ^ (c * ((n + 1) ^ (k + 1) * (s + 1))) := by
        apply Nat.pow_le_pow_right two_pos
        calc c * ((n + 1) ^ k * (s + 1)) * m ≤ c * ((n + 1) ^ k * (s + 1)) * (n + 1) :=
              Nat.mul_le_mul_left _ hm
          _ = c * ((n + 1) ^ (k + 1) * (s + 1)) := by rw [pow_succ]; ring

lemma one : Bd n s 1 0 k := by simp [Bd]

lemma two : Bd n s 2 1 0 := by
  unfold Bd
  simp only [pow_zero, one_mul]
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right two_pos (by omega)

lemma nat (n s : ℕ) : Bd n s n 1 1 := by
  unfold Bd
  refine (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos ?_)
  rw [pow_one, one_mul]; nlinarith

lemma fact (n s : ℕ) : Bd n s n.factorial 1 2 := by
  unfold Bd
  calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le n
    _ = 2 ^ (n * n) := by rw [← pow_mul]
    _ ≤ 2 ^ (1 * ((n + 1) ^ 2 * (s + 1))) := by
        apply Nat.pow_le_pow_right two_pos
        rw [one_mul]
        calc n * n ≤ (n + 1) ^ 2 := by nlinarith
          _ ≤ (n + 1) ^ 2 * (s + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos s)

lemma size (n β : ℕ) : Bd n (Nat.size β) (1 + β) 1 0 := by
  unfold Bd
  have := Nat.lt_size_self β
  calc 1 + β ≤ 2 ^ Nat.size β := by omega
    _ ≤ 2 ^ (1 * ((n + 1) ^ 0 * (Nat.size β + 1))) := Nat.pow_le_pow_right two_pos (by simp)

lemma one_add (h : Bd n s X c k) : Bd n s (1 + X) (c + 1) k := by
  have := (one (n := n) (s := s) (k := k)).add h
  exact this.mono (by omega) le_rfl

lemma add_one (h : Bd n s X c k) : Bd n s (X + 1) (c + 1) k := by
  have := h.add (one (n := n) (s := s) (k := k))
  exact this.mono (by omega) le_rfl

/-! The factors of the closed forms, from `Bd (1 + β) c k`. -/

variable {β : ℕ}

lemma lamN (hb : Bd n s (1 + β) c k) : Bd n s (LamN n β) (c + 1) (k + 1) := by
  have := ((nat n s).mono le_rfl (by omega : 1 ≤ k + 1)).mul (hb.pow (by omega : n ≤ n + 1))
  unfold LamN; exact this.mono (by omega) le_rfl

lemma cBN' (hb : Bd n s (1 + β) c k) : Bd n s (cBN n β) (2 * c + 3) (k + 1) := by
  have := ((lamN hb).add (hb.pow (by omega : n ≤ n + 1))).add_one
  unfold LamN at this; unfold cBN; exact this.mono (by omega) le_rfl

lemma cCN' (hb : Bd n s (1 + β) c k) : Bd n s (cCN n β) (2 * c + 4) (k + 2) := by
  have := ((fact n s).mono le_rfl (by omega : 2 ≤ k + 2)).mul ((cBN' hb).pow (by omega : n ≤ n + 1))
  unfold cCN; exact this.mono (by omega) le_rfl

lemma nb_cCN (hb : Bd n s (1 + β) c k) : Bd n s (n * (1 + β) * cCN n β) (3 * c + 5) (k + 2) := by
  have := (((nat n s).mono le_rfl (by omega : 1 ≤ k + 2)).mul (hb.mono le_rfl (by omega))).mul (cCN' hb)
  exact this.mono (by omega) le_rfl

lemma n_cCN (hb : Bd n s (1 + β) c k) : Bd n s (n * cCN n β) (2 * c + 5) (k + 2) := by
  have := ((nat n s).mono le_rfl (by omega : 1 ≤ k + 2)).mul (cCN' hb)
  exact this.mono (by omega) le_rfl

lemma KcN' (hb : Bd n s (1 + β) c k) : Bd n s (KcN n β) (5 * c + 11) (k + 3) := by
  have h1 := (nb_cCN hb).mono le_rfl (by omega : k + 2 ≤ k + 3)
  have h2 := (n_cCN hb).one_add.pow (by omega : n - 1 ≤ n + 1)
  have := h1.mul h2
  unfold KcN; exact this.mono (by omega) le_rfl

lemma KgInvN' (hb : Bd n s (1 + β) c k) : Bd n s (KgInvN n β) (5 * c + 11) (k + 3) := by
  have h1 := (nb_cCN hb).one_add.pow (by omega : n - 1 ≤ n + 1)
  have h2 := (n_cCN hb).mono le_rfl (by omega : k + 2 ≤ k + 3)
  have := h1.mul h2
  unfold KgInvN; exact this.mono (by omega) le_rfl

lemma wT' (hb : Bd n s (1 + β) c k) : Bd n s (wT n β) (c + 3) (k + 1) := by
  have := ((nat n s).mono le_rfl (by omega : 1 ≤ k + 1)).add (lamN hb)
  unfold LamN at this; unfold wT; exact this.mono (by omega) le_rfl

end Bd

/-- `BnC n βin ≤ 2^(102 (n+1)⁵ (size βin + 1))`. -/
theorem bd_BnC (n β : ℕ) : Bd n (Nat.size β) (BnC n β) 102 5 := by
  have hb0 := Bd.size n β
  have h1 := (Bd.wT' hb0).one_add
  have h2 := (Bd.wT' h1).one_add
  have hX3 : Bd n (Nat.size β) (KgInvN n (wT n (wT n β)) + 1) 57 5 := (Bd.KgInvN' h2).add_one
  have hX1a : Bd n (Nat.size β) (KcN n β + 1) 17 3 := (Bd.KcN' hb0).add_one
  have hL : Bd n (Nat.size β) (LamN n β) 2 1 := Bd.lamN hb0
  have hCn : Bd n (Nat.size β) (cCN n β ^ n) 6 3 := (Bd.cCN' hb0).pow (m := n) (by omega)
  have hLL : Bd n (Nat.size β) (LamN n β * LamN n β) 4 3 :=
    (hL.mul hL).mono (c' := 4) (k' := 3) le_rfl (by omega)
  have h2' : Bd n (Nat.size β) 2 1 3 := Bd.two.mono (c' := 1) (k' := 3) le_rfl (by omega)
  have hY : Bd n (Nat.size β) (LamN n β * LamN n β * cCN n β ^ n + cCN n β ^ n + 2) 19 3 :=
    (((hLL.mul hCn).add hCn).add h2').mono le_rfl le_rfl
  have hX1 := hX1a.mul hY
  have h2a : Bd n (Nat.size β) 2 1 1 := Bd.two.mono (c' := 1) (k' := 1) le_rfl (by omega)
  have h2n : Bd n (Nat.size β) (2 * n + 1) 3 1 := (h2a.mul (Bd.nat n (Nat.size β))).add_one
  have hX2a : Bd n (Nat.size β) (2 * (2 * n + 1) * LamN n β) 6 2 :=
    ((h2a.mul h2n).mul hL).mono (c' := 6) (k' := 2) le_rfl (by omega)
  have hX2b : Bd n (Nat.size β) ((LamN n β + 1) ^ (n - 1)) 3 2 := hL.add_one.pow (m := n - 1) (by omega)
  have hX2 := hX2a.mul hX2b
  have := ((hX1.mono (c' := 36) (k' := 5) le_rfl (by omega)).mul
    (hX2.mono (c' := 9) (k' := 5) le_rfl (by omega))).mul hX3
  unfold BnC
  exact this.mono (by norm_num) le_rfl

/-- **The size bound**: `Nat.size (BnC n βin) ≤ 103 (n+1)⁵ (size βin + 1)`, a polynomial in `n` and the bit
size of `βin`. -/
theorem size_BnC (n β : ℕ) : Nat.size (BnC n β) ≤ 103 * (n + 1) ^ 5 * (Nat.size β + 1) := by
  have h := bd_BnC n β
  unfold Bd at h
  rw [Nat.size_le]
  have hM := Bd.one_le_M n (Nat.size β) 5
  calc BnC n β ≤ 2 ^ (102 * ((n + 1) ^ 5 * (Nat.size β + 1))) := h
    _ < 2 ^ (103 * (n + 1) ^ 5 * (Nat.size β + 1)) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

/-! ### Real arithmetic -/

/-- The wall-ratio window from two-sided bounds on the two functionals. -/
lemma ratio_bounds {x y s Λ C : ℝ} (hn : 0 < n) (hx0 : x ≠ 0)
    (hxl : 1 ≤ |x| * C ^ (n - 1)) (hxu : |x| ≤ C) (hyl : 1 ≤ |y| * C ^ (n - 1)) (hyu : |y| ≤ C)
    (hs1 : 1 ≤ s) (hsΛ : s ≤ Λ) :
    1 / (Λ ^ 2 * C ^ n) ≤ |y| / (s ^ 2 * |x|) ∧ |y| / (s ^ 2 * |x|) ≤ C ^ n := by
  have hx : 0 < |x| := abs_pos.2 hx0
  have hC : 0 < C := hx.trans_le hxu
  have hCn : C ^ n = C * C ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hCp : 0 < C ^ (n - 1) := pow_pos hC _
  have hs : 0 < s := by linarith
  have hΛ : 0 < Λ := by linarith
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have hs2Λ : s ^ 2 ≤ Λ ^ 2 := by nlinarith
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    -- `s² |x| ≤ Λ² C ≤ Λ² C (|y| C^{n-1}) = |y| Λ² Cⁿ`
    calc s ^ 2 * |x| ≤ Λ ^ 2 * C := mul_le_mul hs2Λ hxu hx.le (by positivity)
      _ ≤ Λ ^ 2 * C * (|y| * C ^ (n - 1)) := le_mul_of_one_le_right (by positivity) hyl
      _ = |y| * (Λ ^ 2 * C ^ n) := by rw [hCn]; ring
  · rw [div_le_iff₀ (by positivity)]
    -- `|y| ≤ C ≤ C (|x| C^{n-1}) = Cⁿ |x| ≤ Cⁿ s² |x|`
    calc |y| ≤ C := hyu
      _ ≤ C * (|x| * C ^ (n - 1)) := le_mul_of_one_le_right hC.le hxl
      _ = C ^ n * |x| := by rw [hCn]; ring
      _ ≤ C ^ n * (s ^ 2 * |x|) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith

/-- `log ρ ≥ 1/(Λ (Λ+1)^{n-1})` from `ρ - 1 ≥ (Λ+1)^{1-n}` and `ρ ≤ Λ`. -/
lemma log_ge {ρ Λ : ℝ} (m : ℕ) (hρ : 1 < ρ) (hρΛ : ρ ≤ Λ) (h1 : 1 ≤ (ρ - 1) * (Λ + 1) ^ m) :
    1 / (Λ * (Λ + 1) ^ m) ≤ Real.log ρ := by
  have hΛ : 0 < Λ := by linarith
  have hp : 0 < (Λ + 1) ^ m := by positivity
  have h2 := log_one_add_ge (η := ρ - 1) (by linarith)
  rw [show 1 + (ρ - 1) = ρ by ring] at h2
  refine le_trans ?_ h2
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith

/-- **The cap inequality `hBn` in closed form.** -/
lemma hBn_closed (β : ℕ) (hn : 0 < n) {δ : ℝ}
    (hδ : 1 / (2 * (2 * n + 1) * (LamN n β : ℝ) * ((LamN n β : ℝ) + 1) ^ (n - 1)) ≤ δ) :
    Real.sqrt (Kc n β) * (1 / Real.sqrt (1 / ((LamN n β : ℝ) ^ 2 * cC n β ^ n)) + Real.sqrt (cC n β ^ n)) ≤
      min δ 2 * Real.sqrt (nuLow n (wT n (wT n β))) * (BnC n β : ℝ) := by
  set Λ : ℝ := (LamN n β : ℝ) with hΛdef
  set C : ℝ := cC n β with hCdef
  set ν := nuLow n (wT n (wT n β)) with hνdef
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛdef]; unfold LamN; push_cast
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (1 : ℝ) ≤ (1 + β) ^ n := one_le_pow₀ (by linarith [(Nat.cast_nonneg β : (0 : ℝ) ≤ β)])
    nlinarith
  have hC0 : 0 < C := cC_pos n β
  have hCn : 0 < C ^ n := pow_pos hC0 n
  have hν : 0 < ν := nuLow_pos n _ hn
  have hKc := Kc_nonneg n β
  -- the left side
  have hL : Real.sqrt (Kc n β) * (1 / Real.sqrt (1 / (Λ ^ 2 * C ^ n)) + Real.sqrt (C ^ n)) ≤
      ((KcN n β : ℝ) + 1) * (Λ * Λ * C ^ n + C ^ n + 2) := by
    have h1 : Real.sqrt (Kc n β) ≤ (KcN n β : ℝ) + 1 :=
      (sqrt_le_add_one hKc).trans (by linarith [Kc_le n β])
    have h2 : 1 / Real.sqrt (1 / (Λ ^ 2 * C ^ n)) ≤ Λ * Λ * C ^ n + 1 := by
      have := inv_sqrt_le' (1 / (Λ ^ 2 * C ^ n)) (by positivity)
      rw [one_div_one_div] at this; nlinarith
    have h3 : Real.sqrt (C ^ n) ≤ C ^ n + 1 := sqrt_le_add_one hCn.le
    have h4 : 0 ≤ 1 / Real.sqrt (1 / (Λ ^ 2 * C ^ n)) + Real.sqrt (C ^ n) := by positivity
    calc Real.sqrt (Kc n β) * (1 / Real.sqrt (1 / (Λ ^ 2 * C ^ n)) + Real.sqrt (C ^ n))
        ≤ ((KcN n β : ℝ) + 1) * (1 / Real.sqrt (1 / (Λ ^ 2 * C ^ n)) + Real.sqrt (C ^ n)) :=
          mul_le_mul_of_nonneg_right h1 h4
      _ ≤ ((KcN n β : ℝ) + 1) * (Λ * Λ * C ^ n + C ^ n + 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  -- the factors of the right side
  set X2 : ℝ := 2 * (2 * n + 1) * Λ * (Λ + 1) ^ (n - 1) with hX2
  have hX2pos : 0 < X2 := by positivity
  have hδl : 1 / X2 ≤ min δ 2 := by
    refine le_min hδ ?_
    have : 1 ≤ X2 := by
      rw [hX2]
      have h1 : (1 : ℝ) ≤ (Λ + 1) ^ (n - 1) := one_le_pow₀ (by linarith)
      have h2 : (1 : ℝ) ≤ 2 * (2 * n + 1) := by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ 2 * (2 * n + 1) * Λ * (Λ + 1) ^ (n - 1) := by gcongr
    rw [div_le_iff₀ hX2pos]; linarith
  set X3 : ℝ := (KgInvN n (wT n (wT n β)) : ℝ) + 1 with hX3
  have hνX3 : 1 ≤ Real.sqrt ν * X3 := by
    have h1 := inv_sqrt_le' ν hν
    have h2 := inv_nuLow_le n (wT n (wT n β))
    have hs := Real.sqrt_pos.2 hν
    have : 1 / Real.sqrt ν ≤ X3 := by rw [hX3]; rw [← hνdef] at h2; linarith
    rw [div_le_iff₀ hs] at this; linarith
  have hBn : (BnC n β : ℝ) = ((KcN n β : ℝ) + 1) * (Λ * Λ * C ^ n + C ^ n + 2) * X2 * X3 := by
    rw [hΛdef, hCdef, hX2, hX3, cC_eq]; unfold BnC; push_cast; ring
  rw [hBn]
  set X1 : ℝ := ((KcN n β : ℝ) + 1) * (Λ * Λ * C ^ n + C ^ n + 2)
  have hX1 : 0 ≤ X1 := by positivity
  calc Real.sqrt (Kc n β) * (1 / Real.sqrt (1 / (Λ ^ 2 * C ^ n)) + Real.sqrt (C ^ n)) ≤ X1 := hL
    _ = X1 * (1 / X2 * X2) * 1 := by field_simp
    _ ≤ X1 * (1 / X2 * X2) * (Real.sqrt ν * X3) := by
        apply mul_le_mul_of_nonneg_left hνX3; field_simp; exact hX1
    _ ≤ X1 * (min δ 2 * X2) * (Real.sqrt ν * X3) := by gcongr
    _ = min δ 2 * Real.sqrt ν * (X1 * X2 * X3) := by ring

section Frame

variable {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B) (hwild : IsWild B)
  (sd : SpectralData B)
include hskew hup hconn hwild

/-- **The adjugate rows are rank-one multiples of `ℓ^± ∘ L`.** -/
lemma adj_rows {L U : Mat n} (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)
    (hcox : coxeter B * L = L * reflProd (U + Uᵀ) simple) (r : Fin n) :
    (∃ ap : ℝ, ∀ a, adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) r a =
      ap * ev (ellP sd) (L *ᵥ simple a)) ∧
    (∃ bm : ℝ, ∀ a, adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) r a =
      bm * ev (ellM sd) (L *ᵥ simple a)) := by
  set Φin := toReal (reflProd (U + Uᵀ) simple) with hΦin
  set P := toReal L with hPdef
  have hdetL : IsUnit L.det := det_isUnit_of_gram (companion_isUnitri B) hU hgram
  have hdetP : IsUnit P.det := by
    rw [hPdef, show (toReal L).det = ((L.det : ℤ) : ℝ) from (RingHom.map_det _ _).symm]
    exact hdetL.map (Int.castRingHom ℝ)
  set Q := P⁻¹ with hQdef
  have hPQ : P * Q = 1 := mul_nonsing_inv P hdetP
  have hQP : Q * P = 1 := nonsing_inv_mul P hdetP
  have hconj : Φin = Q * toReal (coxeter B) * P := by
    have h := congrArg toReal hcox
    rw [toReal_mul, toReal_mul] at h
    calc Φin = Q * (P * Φin) := by rw [← Matrix.mul_assoc, hQP, Matrix.one_mul]
      _ = Q * toReal (coxeter B) * P := by rw [← h, Matrix.mul_assoc]
  have hsc : ∀ μ : ℝ, scalar (Fin n) μ - Φin = Q * (scalar (Fin n) μ - toReal (coxeter B)) * P := fun μ => by
    rw [hconj, Matrix.mul_sub, Matrix.sub_mul, scalar_eq_smul_one, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hQP]
  have hev : ∀ (ℓ : Fin n → ℝ) (a : Fin n), (Pᵀ *ᵥ ℓ) a = ev ℓ (L *ᵥ simple a) := by
    intro ℓ a; rw [mulVec_transpose]; exact Accel.vecMul_toReal_apply ℓ L a
  obtain ⟨cm, -, hadjm⟩ := adj_coxeter_inv hskew hup hconn hwild sd
  constructor
  · refine ⟨eval sd.ρ (derivative (toReal (coxeter B)).charpoly) / (ellP sd ⬝ᵥ sd.yp) * (Q *ᵥ sd.yp) r,
      fun a => ?_⟩
    rw [hsc, adjugate_conj hPQ hQP,
      conj_rank_one_apply (fun i k => adj_coxeter hskew hup hconn hwild sd i k) r a, hev]
  · refine ⟨cm * (Q *ᵥ sd.ym) r, fun a => ?_⟩
    rw [hsc, adjugate_conj hPQ hQP, conj_rank_one_apply hadjm r a, hev]

/-- `ℓ^±` do not vanish on real roots. -/
lemma ell_ne {L : Mat n} (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a)) (a : Fin n) :
    ev (ellP sd) (L *ᵥ simple a) ≠ 0 ∧ ev (ellM sd) (L *ᵥ simple a) ≠ 0 := by
  obtain ⟨h1, h2⟩ := pq_ne_zero hskew hup hconn hwild sd (hroots a)
  rw [pF, ev_neg_fun, neg_ne_zero] at h1
  rw [qF, ev_neg_fun, neg_ne_zero] at h2
  exact ⟨h1, h2⟩

end Frame

/-! ### The main theorem -/

section Main

variable {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B) (hwild : IsWild B)
  (sd : SpectralData B)
include hskew hup hconn hwild

/-- **The closed-form cap at a grid value.** In the input frame (`Lᵀ U₀ L = U`, `Φ L = L Φ_in`, `hBs`), with
order-frame entries `|U i k| ≤ βin`, rows `r₊, r₋` with nonzero adjugate rows, and transported basis vectors
`L e_a` that are real roots: for every sign/constant choice `σ, ε, κ, A` satisfying the conclusion of
`psiF_phiU` (at `q = 2n+1`, `t^q = ρ`) and every `j ≤ 2n`, with `u = A/(t^j)²` and
`δ = log ρ / (2(2n+1))`, all the hypotheses of `Accel.caps_height` hold:
* `hβ` with `β = wT n βin`;
* `hne`;
* `hK`, `hr`, `hrlo` with `Kmax = Kc n βin`, `rlo = 1/(Λ² cCⁿ)`, `rhi = cCⁿ`;
* `hBn` with `Bn = BnC n βin`. -/
theorem caps_closed {L U : Mat n} (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)
    (hcox : coxeter B * L = L * reflProd (U + Uᵀ) simple) {Bs : List (Matrix (Fin n) (Fin n) ℤ)}
    (hBs : ∀ (μ : ℝ) (i k : Fin n), adjugate (scalar (Fin n) μ - toReal (reflProd (U + Uᵀ) simple)) i k =
      ∑ m ∈ Finset.range Bs.length, ((Bs.getD m 0) i k : ℝ) * μ ^ m)
    {t : ℝ} (ht : 0 < t) (htq : t ^ (2 * n + 1) = sd.ρ) {rp rm : Fin n}
    (hp0 : ∃ a, adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp a ≠ 0)
    (hm0 : ∃ a, adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm a ≠ 0)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    {βin : ℕ} (hβin : ∀ i k, |U i k| ≤ βin)
    {σ ε : ℤ} {κ A : ℝ} (hσ : σ = 1 ∨ σ = -1) (hε : ε = 1 ∨ ε = -1) (hκ : 0 < κ) (hA : 0 < A)
    {j : ℕ} (hj : j ≤ 2 * n)
    (hψ : ∀ v : Vec n, ev ((σ : ℝ) • Exact.psiF Bs rp rm ε (2 * n + 1) j t) v =
      (t ^ j * κ) * ev (phiU sd (A / (t ^ j) ^ 2)) (L *ᵥ v)) :
    (∀ i k, |B i k| ≤ (wT n βin : ℤ)) ∧
    (∀ a, ev (ellP sd) (L *ᵥ simple a) ≠ 0 ∧ ev (ellM sd) (L *ᵥ simple a) ≠ 0) ∧
    ∃ Kmax rlo rhi : ℝ, 0 < rlo ∧
      (∀ a, |ev (ellP sd) (L *ᵥ simple a) * ev (ellM sd) (L *ᵥ simple a)| / |ellP sd ⬝ᵥ sd.yp| ≤ Kmax) ∧
      (∀ a, rlo ≤ A / (t ^ j) ^ 2 * |ev (ellM sd) (L *ᵥ simple a)| / |ev (ellP sd) (L *ᵥ simple a)| ∧
        A / (t ^ j) ^ 2 * |ev (ellM sd) (L *ᵥ simple a)| / |ev (ellP sd) (L *ᵥ simple a)| ≤ rhi) ∧
      Real.sqrt Kmax * (1 / Real.sqrt rlo + Real.sqrt rhi) ≤
        min (Real.log sd.ρ / (2 * (2 * n + 1))) 2 * Real.sqrt (nuLow n (wT n (wT n βin))) *
          (BnC n βin : ℝ) := by
  have hn : 0 < n := pos_of_spectralData sd
  have hρ1 := sd.one_lt
  set c := reflProd (U + Uᵀ) simple with hc
  set Q' := quiverOfGram U with hQ'
  have hcU : companion Q' = U := companion_quiverOfGram hU
  have hβ' : ∀ i k, |Q' i k| ≤ βin := quiverOfGram_abs_le hβin
  have hcQ : reflProd (companion Q' + (companion Q')ᵀ) simple = c := by rw [hcU]
  have hdetL : IsUnit L.det := det_isUnit_of_gram (companion_isUnitri B) hU hgram
  have hcharp : (coxeter B).charpoly = c.charpoly := charpoly_eq_of_conj hdetL hcox
  have hρroot : (c.charpoly.map (algebraMap ℤ ℂ)).IsRoot (sd.ρ : ℂ) := by
    rw [← hcharp]; exact isRoot_of_eig sd.yp_eig (vec_ne_zero_of_pos hn sd.yp_pos)
  have hρiroot : (c.charpoly.map (algebraMap ℤ ℂ)).IsRoot ((sd.ρ⁻¹ : ℝ) : ℂ) := by
    rw [← hcharp]; exact isRoot_of_eig sd.ym_eig (vec_ne_zero_of_pos hn sd.ym_pos)
  -- `ρ ≤ Λ` and `ρ - 1 ≥ (Λ + 1)^{1-n}`
  have hΛ : sd.ρ ≤ (LamN n βin : ℝ) := by
    have hne : c.charpoly.map (algebraMap ℤ ℂ) ≠ 0 := ((Matrix.charpoly_monic c).map _).ne_zero
    have := cox_eigenvalue_le hβ' (z := (sd.ρ : ℂ)) (by rw [hcQ]; exact (mem_roots hne).2 hρroot)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at this
    unfold LamN; push_cast; exact this
  have hΛpos : (0 : ℝ) < LamN n βin := by linarith
  have hρm1 : 1 ≤ (sd.ρ - 1) * ((LamN n βin : ℝ) + 1) ^ (n - 1) := by
    have := rho_sub_one_ge hβ' hρ1 (by
      rw [hcQ, ← hcharp, algebraMap_int_eq]; exact sd.isRoot)
    unfold LamN; push_cast; exact this
  -- the seed weights
  have hwt : ∀ i k, |B i k| ≤ (wT n βin : ℤ) := by
    have htr : trace c ≤ n * (1 + βin) ^ n := by
      simp only [Matrix.trace, Matrix.diag]
      calc ∑ i, c i i ≤ ∑ i, |c i i| := Finset.sum_le_sum fun i _ => le_abs_self _
        _ ≤ ∑ _i : Fin n, ((1 + βin) ^ n : ℤ) := Finset.sum_le_sum fun i _ => by
            have := cox_abs_le hβ' i i; rwa [hcQ] at this
        _ = n * (1 + βin) ^ n := by simp
    have hsum := sum_sq_le_trace hskew hup
    rw [trace_eq_of_charpoly_eq hcharp] at hsum
    exact weights_le hskew (by unfold wT; push_cast; linarith)
  -- nonvanishing
  have hne := ell_ne hskew hup hconn hwild sd hroots
  -- the rows
  obtain ⟨⟨ap, hap⟩, -⟩ := adj_rows hskew hup hconn hwild sd hgram hU hcox rp
  obtain ⟨-, ⟨bm, hbm⟩⟩ := adj_rows hskew hup hconn hwild sd hgram hU hcox rm
  rw [← hc] at hap hbm
  have hap0 : ap ≠ 0 := by
    obtain ⟨a, ha⟩ := hp0; rw [hap] at ha; intro h; exact ha (by rw [h, zero_mul])
  have hbm0 : bm ≠ 0 := by
    obtain ⟨a, ha⟩ := hm0; rw [hbm] at ha; intro h; exact ha (by rw [h, zero_mul])
  set lamP : Fin n → ℝ := fun a => adjugate (scalar (Fin n) sd.ρ - toReal c) rp a with hlamP
  set lamM : Fin n → ℝ := fun a => adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal c) rm a with hlamM
  have hlamP0 : ∀ a, lamP a ≠ 0 := fun a => by
    simp only [hlamP, hap]; exact mul_ne_zero hap0 (hne a).1
  have hlamM0 : ∀ a, lamM a ≠ 0 := fun a => by
    simp only [hlamM, hbm]; exact mul_ne_zero hbm0 (hne a).2
  -- the two-sided bounds
  have hbdP : ∀ a, 1 ≤ |lamP a| * cC n βin ^ (n - 1) ∧ |lamP a| ≤ cC n βin := fun a => by
    have := adj_entry_bounds hβ' (μ := sd.ρ) (by rw [hcQ]; exact hρroot) rp a
    rw [hcQ] at this
    exact ⟨this.2 (hlamP0 a), this.1⟩
  have hbdM : ∀ a, 1 ≤ |lamM a| * cC n βin ^ (n - 1) ∧ |lamM a| ≤ cC n βin := fun a => by
    have := adj_entry_bounds hβ' (μ := sd.ρ⁻¹) (by rw [hcQ]; exact hρiroot) rm a
    rw [hcQ] at this
    exact ⟨this.2 (hlamM0 a), this.1⟩
  -- the grid point
  have ht1 : 1 < t := by
    by_contra h; push Not at h
    have : t ^ (2 * n + 1) ≤ 1 := pow_le_one₀ ht.le h
    linarith
  set s := t ^ j with hsdef
  have hs1 : 1 ≤ s := one_le_pow₀ ht1.le
  have hsρ : s ≤ sd.ρ := by
    rw [← htq]; exact pow_le_pow_right₀ ht1.le (by omega)
  have hs : 0 < s := by linarith
  have hη : 0 < s * κ := mul_pos hs hκ
  have hu : 0 < A / s ^ 2 := by positivity
  -- the wall ratios via `r_eq`
  have hσabs : |(σ : ℝ)| = 1 := by rcases hσ with h | h <;> simp [h]
  have hεabs : |(ε : ℝ)| = 1 := by rcases hε with h | h <;> simp [h]
  have hlp : ∀ v, ev ((σ : ℝ) • lamP) v = (σ * ap) * ev (ellP sd) (L *ᵥ v) := by
    intro v
    rw [ev_smul_fun, ev_mulVec_expand, mul_assoc, Finset.mul_sum]
    congr 1
    show ∑ a, lamP a * (v a : ℝ) = _
    exact Finset.sum_congr rfl fun a _ => by simp only [hlamP, hap]; ring
  have hlm : ∀ v, ev (((σ * ε : ℤ) : ℝ) • lamM) v =
      (((σ * ε : ℤ) : ℝ) * bm) * ev (ellM sd) (L *ᵥ v) := by
    intro v
    rw [ev_smul_fun, ev_mulVec_expand, mul_assoc, Finset.mul_sum]
    congr 1
    show ∑ a, lamM a * (v a : ℝ) = _
    exact Finset.sum_congr rfl fun a _ => by simp only [hlamM, hbm]; ring
  have hψdef : ∀ v, ev ((σ : ℝ) • Exact.psiF Bs rp rm ε (2 * n + 1) j t) v =
      s * ev ((σ : ℝ) • lamP) v + s⁻¹ * ev (((σ * ε : ℤ) : ℝ) • lamM) v := by
    intro v
    simp only [ev_smul_fun]
    unfold ev
    simp only [psiF_split hBs htq rp rm ε j, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hlamP, hlamM, ← hsdef]; push_cast; ring
  have hratio : ∀ a, A / s ^ 2 * |ev (ellM sd) (L *ᵥ simple a)| / |ev (ellP sd) (L *ᵥ simple a)| =
      |lamM a| / (s ^ 2 * |lamP a|) := by
    intro a
    rw [Accel.r_eq hskew hup sd hgram hU hs hη hu hlp hlm hψdef hψ a (hne a).1 (hne a).2,
      ev_simple, ev_simple, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      abs_mul, abs_mul, hσabs, Int.cast_mul, abs_mul, hσabs, hεabs]
    ring
  refine ⟨hwt, hne, Kc n βin, 1 / ((LamN n βin : ℝ) ^ 2 * cC n βin ^ n), cC n βin ^ n, ?_, ?_, ?_, ?_⟩
  · have := cC_pos n βin
    positivity
  · intro a
    exact Accel.K_transport hskew hup hconn hwild sd hgram hU hβ' a
  · intro a
    rw [hratio a]
    exact ratio_bounds hn (hlamP0 a) (hbdP a).1 (hbdP a).2 (hbdM a).1 (hbdM a).2 hs1 (hsρ.trans hΛ)
  · refine hBn_closed βin hn ?_
    have hlog := log_ge (n - 1) hρ1 hΛ hρm1
    have hK : (0 : ℝ) < 2 * (2 * n + 1) := by positivity
    calc 1 / (2 * (2 * n + 1) * (LamN n βin : ℝ) * ((LamN n βin : ℝ) + 1) ^ (n - 1))
        = 1 / ((LamN n βin : ℝ) * ((LamN n βin : ℝ) + 1) ^ (n - 1)) / (2 * (2 * n + 1)) := by
          rw [div_div]; ring_nf
      _ ≤ Real.log sd.ρ / (2 * (2 * n + 1)) := div_le_div_of_nonneg_right hlog hK.le

/-- **The closed-form cap at the good grid value.** With the sign choice `σ, ε` and constants `κ, A` of
`psiF_phiU` and the grid index `j ≤ 2n` of `exists_good_grid` (`t^{2n+1} = ρ`), the functional
`ψ = σ ψ_j` has `η = t^j κ`, `u = A/(t^j)²` is `δ`-good with `δ = log ρ/(2(2n+1))`, and the conclusion of
`Accel.caps_height` holds with `β = wT n βin` and `Bn = BnC n βin`: the initial heights satisfy
`|ψ(e_a)| ≤ H` with `H = η √u min(δ,2) √(ν_low |ℓ⁺·y⁺|) · BnC n βin > 0`. -/
theorem caps_closed_height (i0 : Fin n) {L U : Mat n} (hgram : Lᵀ * companion B * L = U)
    (hU : IsUnitri U) (hcox : coxeter B * L = L * reflProd (U + Uᵀ) simple)
    {Bs : List (Matrix (Fin n) (Fin n) ℤ)}
    (hBs : ∀ (μ : ℝ) (i k : Fin n), adjugate (scalar (Fin n) μ - toReal (reflProd (U + Uᵀ) simple)) i k =
      ∑ m ∈ Finset.range Bs.length, ((Bs.getD m 0) i k : ℝ) * μ ^ m)
    {t : ℝ} (ht : 0 < t) (htq : t ^ (2 * n + 1) = sd.ρ) {rp rm : Fin n}
    (hp0 : ∃ a, adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp a ≠ 0)
    (hm0 : ∃ a, adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm a ≠ 0)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgenL : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {βin : ℕ} (hβin : ∀ i k, |U i k| ≤ βin) :
    ∃ (σ ε : ℤ) (κ A : ℝ) (j : ℕ), (σ = 1 ∨ σ = -1) ∧ (ε = 1 ∨ ε = -1) ∧ 0 < κ ∧ 0 < A ∧ j ≤ 2 * n ∧
      (∀ v : Vec n, ev ((σ : ℝ) • Exact.psiF Bs rp rm ε (2 * n + 1) j t) v =
        (t ^ j * κ) * ev (phiU sd (A / (t ^ j) ^ 2)) (L *ᵥ v)) ∧
      (∀ x, Real.log sd.ρ / (2 * (2 * n + 1)) ≤ |Real.log (A / (t ^ j) ^ 2) - Real.log (tu sd x)|) ∧
      (∀ i k, |B i k| ≤ (wT n βin : ℤ)) ∧
      0 < (t ^ j * κ) * (Real.sqrt (A / (t ^ j) ^ 2) * (min (Real.log sd.ρ / (2 * (2 * n + 1))) 2 *
          Real.sqrt (nuLow n (wT n (wT n βin)) * |ellP sd ⬝ᵥ sd.yp|))) * (BnC n βin : ℝ) ∧
      ∀ a, |ev ((σ : ℝ) • Exact.psiF Bs rp rm ε (2 * n + 1) j t) (simple a)| ≤
        (t ^ j * κ) * (Real.sqrt (A / (t ^ j) ^ 2) * (min (Real.log sd.ρ / (2 * (2 * n + 1))) 2 *
          Real.sqrt (nuLow n (wT n (wT n βin)) * |ellP sd ⬝ᵥ sd.yp|))) * (BnC n βin : ℝ) := by
  obtain ⟨σ, ε, κ, A, hσ, hε, hκ, hA, hψ⟩ :=
    psiF_phiU hskew hup hconn hwild sd hgram hU hcox hBs ht htq hp0 hm0
  obtain ⟨j, hj, hgood⟩ := exists_good_grid hskew hup sd hA ht htq
  obtain ⟨hwt, hne, Kmax, rlo, rhi, hrlo, hK, hr, hBn⟩ :=
    caps_closed hskew hup hconn hwild sd hgram hU hcox hBs ht htq hp0 hm0 hroots hβin hσ hε hκ hA hj
      (hψ j)
  have hρ1 := sd.one_lt
  have hη : 0 < t ^ j * κ := by positivity
  have hu : 0 < A / (t ^ j) ^ 2 := by positivity
  have hδ : 0 < Real.log sd.ρ / (2 * (2 * n + 1)) := by have := Real.log_pos hρ1; positivity
  obtain ⟨hH0, hH⟩ := Accel.caps_height hskew hup hconn hwild sd i0 hwt hgram hU hroots hgenL hη hu hδ
    hgood (hψ j) hne hrlo hK hr hBn
  exact ⟨σ, ε, κ, A, j, hσ, hε, hκ, hA, hj, hψ j, hgood, hwt, hH0, hH⟩

end Main

end Caps

end QuiverMutation
