import QuiverMutation.Positivity.PushPos
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber

/-!
# Auxiliary lemmas for the joint step

* `zeroPart_self`, `zval_nsmul`, `pushE_eb`, `pushU_congr`.
* `genFun x`: a real functional vanishing on `ℤⁿ` exactly along `ℚ x` (built from a transcendental number).
* `samePat_lex_realZ`: sign patterns of `lex(realZ y₁, y₂)` and `lex(y₁, y₂)` agree.
* `tdeg_pushE_gt`: degree drop when a non-basis generator is used.
* `no_three_eb`: the zero set of a point `z + t ω(·,v)` of the walk contains at most two basis vectors.
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh Polynomial

variable {n : ℕ}

section General
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] {B : Mat n}
  {S : Set (Fin n →₀ ℕ)} (hS : AddClosed S) (hS0 : (0 : Fin n →₀ ℕ) ∉ S)

include hS0 in
/-- An element supported on the zero set is its own zero part. -/
lemma zeroPart_self {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) (q : Fin n → Γ) (hTq : T ⊆ Szero q S)
    {x : (OpFam n)ˣ} (hx : x ∈ G B T hT) : zeroPart B S hS q x = x :=
  zeroPart_eq hS hS0 q ⟨G_mono hT (hS.zero q) hTq hx, 1, (G B _ _).one_mem, 1, (G B _ _).one_mem, by simp⟩

lemma zval_nsmul (z : Fin n → Γ) (s : ℕ) (a : Fin n →₀ ℕ) : zval z (s • a) = s • zval z a := by
  simp only [zval, Finsupp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

end General

lemma pushE_eb {j k : ℕ} (v : Fin j → (Fin k →₀ ℕ)) (a : Fin j) : pushE v (eb a) = v a := by
  classical
  rw [pushE_apply, Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Finsupp.single_apply, Ne.symm hb]
  · simp

lemma pushU_congr {j k : ℕ} {v : Fin j → (Fin k →₀ ℕ)} (hv : ∀ a, v a ≠ 0) {B : Mat k} (hB : IsSkew B)
    {T T' : Set (Fin j →₀ ℕ)} (hT : AddClosed T) (hT' : AddClosed T') (φ : G (pullB B v) T hT)
    (φ' : G (pullB B v) T' hT') (h : φ.1 = φ'.1) : pushU hv hB hT φ = pushU hv hB hT' φ' := by
  apply Units.ext
  rw [pushU_val, pushU_val, h]

/-! ### A generic functional on `x^⊥` -/

/-- An integer relation among the powers of `liouvilleNumber 2` is trivial. -/
lemma int_rel_trivial {r : ℕ} (u : Fin r → ℤ) (h : ∑ i, (u i : ℝ) * liouvilleNumber 2 ^ (i : ℕ) = 0) :
    u = 0 := by
  classical
  by_contra hne
  apply transcendental_liouvilleNumber (le_refl 2)
  refine ⟨∑ i, Polynomial.C (u i) * Polynomial.X ^ (i : ℕ), ?_, ?_⟩
  · intro hp
    apply hne
    funext i
    have := congrArg (fun p => Polynomial.coeff p (i : ℕ)) hp
    simpa [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj] using this
  · simpa [map_sum] using h

noncomputable def tauL {r : ℕ} (i : Fin r) : ℝ := liouvilleNumber 2 ^ (i : ℕ)

/-- `y(c) = (τ·c)|x|² − (τ·x)(x·c)`. -/
noncomputable def genFun {r : ℕ} (x : Fin r →₀ ℕ) : Fin r → ℝ := fun i =>
  tauL i * ((∑ l, (x l : ℤ) * x l : ℤ) : ℝ) - (∑ l, tauL l * (x l : ℝ)) * (x i : ℝ)

lemma zvalZ_genFun {r : ℕ} (x : Fin r →₀ ℕ) (c : Fin r → ℤ) :
    zvalZ (genFun x) c = ∑ i, (((∑ l, (x l : ℤ) * x l) * c i - (∑ l, (x l : ℤ) * c l) * x i : ℤ) : ℝ) * tauL i := by
  simp only [zvalZ, genFun]
  have e1 : ∑ i, (c i : ℝ) * (tauL i * ((∑ l, (x l : ℤ) * x l : ℤ) : ℝ) - (∑ l, tauL l * (x l : ℝ)) * (x i : ℝ)) =
      (∑ i, (c i : ℝ) * tauL i) * ((∑ l, (x l : ℤ) * x l : ℤ) : ℝ) -
        (∑ l, tauL l * (x l : ℝ)) * ∑ i, (c i : ℝ) * x i := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, ((((∑ l, (x l : ℤ) * x l) * c i - (∑ l, (x l : ℤ) * c l) * x i : ℤ)) : ℝ) * tauL i =
      ((∑ l, (x l : ℤ) * x l : ℤ) : ℝ) * (∑ i, (c i : ℝ) * tauL i) -
        ((∑ l, (x l : ℤ) * c l : ℤ) : ℝ) * (∑ l, tauL l * (x l : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [e1, e2]
  have e3 : ((∑ l, (x l : ℤ) * c l : ℤ) : ℝ) = ∑ i, (c i : ℝ) * x i := by
    push_cast; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e3]; ring

lemma genZ_genFun {r : ℕ} {x : Fin r →₀ ℕ} (hx : x ≠ 0) : GenZ (genFun x) x := by
  intro c hc
  rw [zvalZ_genFun] at hc
  have hu := int_rel_trivial _ hc
  refine ⟨∑ l, (x l : ℤ) * x l, ∑ l, (x l : ℤ) * c l, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := exists_ne_of_ne_zero hx
    have : 0 < (x k : ℤ) * x k := by
      have : (0 : ℤ) < x k := by exact_mod_cast Nat.pos_of_ne_zero hk
      positivity
    refine (lt_of_lt_of_le this ?_).ne'
    exact Finset.single_le_sum (f := fun l => (x l : ℤ) * x l) (fun l _ => by positivity) (Finset.mem_univ k)
  · funext i
    have := congrFun hu i
    simp only [Pi.zero_apply] at this
    simp only [Pi.smul_apply, smul_eq_mul, toL]
    linarith

lemma zval_genFun_self {r : ℕ} (x : Fin r →₀ ℕ) : zval (genFun x) x = 0 := by
  have := zvalZ_genFun x (toL x)
  rw [zvalZ_toL] at this
  rw [this]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [toL, sub_self, Int.cast_zero, zero_mul]

/-! ### Sign patterns -/

lemma sgnEq_lex_congr {Γ Γ₁ Γ' : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    [AddCommGroup Γ₁] [LinearOrder Γ₁] [IsOrderedAddMonoid Γ₁]
    [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] {x : Γ} {x' : Γ₁} (y : Γ') (h : SgnEq x x') :
    SgnEq (toLex (x, y)) (toLex (x', y)) := by
  by_cases hx : x = 0
  · have hx' : x' = 0 := h.2.1 hx
    exact (sgn_lex_of_eq y hx).trans (sgn_lex_of_eq y hx').symm
  · have hx' : x' ≠ 0 := fun e => hx (h.2.2 e)
    exact ((sgn_lex_of_ne y hx).trans h).trans (sgn_lex_of_ne y hx').symm

lemma samePat_lex_realZ {d : ℕ} {y : Fin n → ℝ} {y₁ : Fin n → ℤ} {y₂ : Fin n → ℝ}
    (h : SamePat d y (lexZ (realZ y₁) y₂)) : SamePat d y (lexZ y₁ y₂) := by
  intro a ha hd
  refine (h a ha hd).trans ?_
  rw [zval_lexZ, zval_lexZ, zval_realZ]
  exact sgnEq_lex_congr _ (sgn_int_real _).symm

lemma SamePat.mono {Γ Γ' : Type*} [AddCommGroup Γ] [LinearOrder Γ] [AddCommGroup Γ'] [LinearOrder Γ']
    {d e : ℕ} {z₁ : Fin n → Γ} {z₂ : Fin n → Γ'} (h : SamePat d z₁ z₂) (hed : e ≤ d) : SamePat e z₁ z₂ :=
  fun a ha he => h a ha (he.trans hed)

/-! ### Degree drop -/

lemma tdeg_pushE_gt {j k : ℕ} {v : Fin j → (Fin k →₀ ℕ)} (hv : ∀ a, v a ≠ 0) {x : Fin j →₀ ℕ} {a : Fin j}
    (hxa : x a ≠ 0) (hva : 2 ≤ tdeg (v a)) : tdeg x + 1 ≤ tdeg (pushE v x) := by
  classical
  rw [tdeg_pushE, tdeg_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have h1 : x a + 1 ≤ x a * tdeg (v a) := by
    have : 1 ≤ x a := Nat.pos_of_ne_zero hxa
    nlinarith
  have h2 : ∑ b ∈ univ.erase a, x b ≤ ∑ b ∈ univ.erase a, x b * tdeg (v b) :=
    Finset.sum_le_sum fun b _ => Nat.le_mul_of_pos_right _ (one_le_tdeg (hv b))
  omega

/-! ### At most two basis vectors in a joint -/

variable {B : Mat n} (hB : IsSkew B)

lemma toL_eb_apply (i x : Fin n) : toL (eb i) x = if x = i then 1 else 0 := by
  classical
  simp only [toL, eb, Finsupp.single_apply]
  split_ifs with h1 h2 h2 <;> simp_all

include hB in
lemma eb_pair_om {z : Fin n → ℝ} {v : Fin n →₀ ℕ} (hv : IsPrim v)
    (hgen : ∀ a ∈ Sall n, zval z a = 0 → Par v a) {t : ℝ} {i j : Fin n} (hij : i ≠ j)
    (hi : zval (zt z (zfun B v) t) (eb i) = 0) (hj : zval (zt z (zfun B v) t) (eb j) = 0) :
    ¬ (om B (eb i) v = 0 ∧ om B (eb j) v = 0) := by
  rintro ⟨h1, h2⟩
  have hp : ∀ x : Fin n, om B (eb x) v = 0 → zval (zt z (zfun B v) t) (eb x) = 0 → v = eb x := by
    intro x hx hz
    apply hv.eq_eb
    apply hgen (eb x) (by simp [Sall])
    rw [zval_zt, zval_zfun, hx] at hz
    simpa using hz
  have := (hp i h1 hi).symm.trans (hp j h2 hj)
  exact hij (Finsupp.single_left_injective one_ne_zero this)

include hB in
lemma eb_pair_zero {z : Fin n → ℝ} {v : Fin n →₀ ℕ} (hz : GenZ z v) {t : ℝ} {i j : Fin n} (hij : i ≠ j)
    (hi : zval (zt z (zfun B v) t) (eb i) = 0) (hj : zval (zt z (zfun B v) t) (eb j) = 0)
    {m k : ℤ} (hk : k ≠ 0)
    (he : k • (om B (eb j) v • toL (eb i) - om B (eb i) v • toL (eb j)) = m • toL v)
    (vi : m * v i = 0) (vj : m * v j = 0) : om B (eb i) v = 0 ∧ om B (eb j) v = 0 := by
  classical
  have hi' := congrFun he i
  have hj' := congrFun he j
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, toL, eb, Finsupp.single_apply] at hi' hj'
  simp only [↓reduceIte, if_neg (Ne.symm hij)] at hi'
  simp only [↓reduceIte, if_neg hij] at hj'
  have e1 : k * om B (eb j) v = 0 := by rw [← vi, ← hi']; push_cast; ring
  have e2 : k * om B (eb i) v = 0 := by
    have : k * om B (eb i) v = -(m * v j) := by rw [← hj']; push_cast; ring
    rw [this, vj, neg_zero]
  constructor
  · rcases mul_eq_zero.1 e2 with h | h
    · exact absurd h hk
    · exact h
  · rcases mul_eq_zero.1 e1 with h | h
    · exact absurd h hk
    · exact h

include hB in
lemma eb_pair_coord {z : Fin n → ℝ} {v : Fin n →₀ ℕ} (hv : IsPrim v) (hz : GenZ z v)
    (hgen : ∀ a ∈ Sall n, zval z a = 0 → Par v a) {t : ℝ} {i j l : Fin n} (hij : i ≠ j) (hli : l ≠ i)
    (hlj : l ≠ j) (hi : zval (zt z (zfun B v) t) (eb i) = 0) (hj : zval (zt z (zfun B v) t) (eb j) = 0) :
    v l = 0 := by
  classical
  obtain ⟨k, m, hk, he⟩ := key_inRay hz hi hj
  have hl := congrFun he l
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, toL, eb, Finsupp.single_apply] at hl
  rw [if_neg (Ne.symm hli), if_neg (Ne.symm hlj)] at hl
  have hl' : m * v l = 0 := by rw [← hl]; push_cast; ring
  rcases mul_eq_zero.1 hl' with hm | hm
  · exfalso
    subst hm
    exact eb_pair_om hB hv hgen hij hi hj (eb_pair_zero hB hz hij hi hj hk he (by simp) (by simp))
  · exact_mod_cast hm

include hB in
/-- **At most two basis vectors** lie in the zero set of a point of the walk. -/
theorem no_three_eb {z : Fin n → ℝ} {v : Fin n →₀ ℕ} (hv : IsPrim v) (hz : GenZ z v)
    (hgen : ∀ a ∈ Sall n, zval z a = 0 → Par v a) {t : ℝ} {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) (hi : zval (zt z (zfun B v) t) (eb i) = 0) (hj : zval (zt z (zfun B v) t) (eb j) = 0)
    (hl : zval (zt z (zfun B v) t) (eb l) = 0) : False := by
  have vj := eb_pair_coord hB hv hz hgen hil (Ne.symm hij) hjl hi hl
  have vi := eb_pair_coord hB hv hz hgen hjl hij hil hj hl
  obtain ⟨k, m, hk, he⟩ := key_inRay hz hi hj
  exact eb_pair_om hB hv hgen hij hi hj (eb_pair_zero hB hz hij hi hj hk he (by simp [vi]) (by simp [vj]))

end QuiverMutation.Positivity
