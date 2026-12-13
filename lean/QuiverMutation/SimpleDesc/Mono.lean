import QuiverMutation.SimpleDesc.Shift

/-!
# SDESC: heights, bins, small steps

`SDESC-PROOF.md` Lemma 1.2 and §4 (Lemma 4.1):

* `heights_le`, `target_lt`: no slot's height increases and the target's height decreases strictly;
* `bin v = ⌊log₂ v⁴⌋` (quarter-bit bins) and its comparison lemmas;
* `small_step`: a step that changes no bin is an unflipped reflection of the target: column `y` becomes
  `e_y − aβ`, all other columns stay, and `4·a·h(β) < H`;
* `eq_height_reject`: a pair of equal heights always rejects (used in Lemma 4.2).
-/

namespace QuiverMutation.SimpleDesc

open Matrix

variable {n : ℕ} {κ : Cfg}

/-! ### Bins -/

/-- The quarter-bit bin `⌊log₂ v⁴⌋`. -/
def bin (v : ℤ) : ℕ := Nat.log 2 (v.toNat ^ 4)

lemma bin_spec {v : ℤ} (hv : 1 ≤ v) : (2 : ℤ) ^ bin v ≤ v ^ 4 ∧ v ^ 4 < 2 ^ (bin v + 1) := by
  have h0 : v.toNat ^ 4 ≠ 0 := pow_ne_zero _ (by omega)
  have h1 := Nat.pow_log_le_self 2 h0
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (v.toNat ^ 4)
  have hc : ((v.toNat ^ 4 : ℕ) : ℤ) = v ^ 4 := by push_cast; rw [Int.toNat_of_nonneg (by omega)]
  constructor
  · rw [← hc]; exact_mod_cast h1
  · rw [← hc]; exact_mod_cast h2

lemma bin_lt_of {v w : ℤ} (hv : 1 ≤ v) (hw0 : 0 ≤ w) (h : 16 * v ^ 4 ≤ w ^ 4) : bin v < bin w := by
  have hw : 1 ≤ w := by
    by_contra hw; push_neg at hw
    have : w = 0 := by omega
    subst this
    nlinarith [pow_pos (show (0 : ℤ) < v by omega) 4]
  obtain ⟨a1, -⟩ := bin_spec hv
  obtain ⟨-, b2⟩ := bin_spec hw
  have : (2 : ℤ) ^ (bin v + 4) < 2 ^ (bin w + 1) := by
    rw [pow_add]; norm_num; linarith
  have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).1 this
  omega

lemma bin_lt_of_two_le {v w : ℤ} (hv : 1 ≤ v) (h : 2 * v ≤ w) : bin v < bin w :=
  bin_lt_of hv (by omega) (by
    have : (2 * v) ^ 4 ≤ w ^ 4 := pow_le_pow_left₀ (by omega) h 4
    nlinarith)

lemma bin_mono {v w : ℤ} (h : v ≤ w) : bin v ≤ bin w := by
  unfold bin
  exact Nat.log_mono_right (Nat.pow_le_pow_left (Int.toNat_le_toNat h) 4)

/-- Equal bins: `w⁴ < 2 v⁴` (for `1 ≤ v ≤ w`). -/
lemma pow_lt_of_bin_eq {v w : ℤ} (hv : 1 ≤ v) (hvw : v ≤ w) (h : bin v = bin w) : w ^ 4 < 2 * v ^ 4 := by
  obtain ⟨a1, -⟩ := bin_spec hv
  obtain ⟨-, b2⟩ := bin_spec (le_trans hv hvw)
  rw [← h] at b2
  have e : (2 : ℤ) ^ (bin v + 1) = 2 * 2 ^ bin v := by ring
  linarith

/-- Equal bins: `4 (w − v) < w` (the drop is less than a quarter). -/
lemma drop_lt_of_bin_eq {v w : ℤ} (hv : 1 ≤ v) (hvw : v ≤ w) (h : bin v = bin w) : 4 * (w - v) < w := by
  have h1 := pow_lt_of_bin_eq hv hvw h
  by_contra hc; push_neg at hc
  have h4 : 4 * v ≤ 3 * w := by linarith
  have : (4 * v) ^ 4 ≤ (3 * w) ^ 4 := pow_le_pow_left₀ (by omega) h4 4
  nlinarith [pow_pos (show (0 : ℤ) < v by omega) 4]

/-- A value in the same bin as `w` and at most `w` exceeds `w/2`. -/
lemma two_gt_of_bin_eq {v w : ℤ} (hv : 1 ≤ v) (hvw : v ≤ w) (h : bin v = bin w) : w < 2 * v := by
  by_contra hc; push_neg at hc
  have := bin_lt_of_two_le hv hc
  omega

/-! ### Heights after a step -/

section
variable {E : Mat n} {h : Vec n} {x y : Fin n}

lemma step_eq_pair (hc : choosePair E h = some (x, y)) : step κ E h = stepPair κ E h x y := by
  simp [step, hc]

lemma pdivMat_zero (x y : Fin n) (hxy : x ≠ y) : pdivMat x y 0 = colOp y (ev y - (2 : ℤ) • ev x) := by
  ext r s
  have h1 := congrFun (col_pdiv x y hxy 0 s) r
  have h2 := congrFun (col_colOp y (ev y - (2 : ℤ) • ev x) s) r
  simp only [col] at h1 h2
  rw [h1, h2]
  by_cases hsx : s = x
  · subst hsx; simp [hxy]
  · by_cases hsy : s = y
    · subst hsy; simp [hsx]; ring
    · simp [hsx, hsy]

end

section
variable {E : Mat n} {h : Vec n} {x y : Fin n} (hE : UnitDiag E) (hpos : ∀ j, 0 < h j)
  (hc : choosePair E h = some (x, y))
include hE hpos hc

/-- The two shapes of a successful step. -/
lemma step_shape {M : Mat n} (hs : step κ E h = .next M) :
    (kOf κ E h x y = 0 ∧ symA E x y = 2 ∧ h x / (h y - h x) ≠ 0 ∧ M = pdivMat x y (h x / (h y - h x)) ∧
        0 < h y - h x ∧ 0 < h x - h x / (h y - h x) * (h y - h x)) ∨
      (0 < hNew κ E h x y ∧ M = colOp y (ev y - aOf κ E h x y • betaOf κ E h x y)) ∨
      (hNew κ E h x y < 0 ∧ 2 * -hNew κ E h x y ≤ h y ∧
        M = colOp y (-(ev y - aOf κ E h x y • betaOf κ E h x y))) := by
  have hxy := choosePair_ne hc
  have hle : h x ≤ h y := by rcases (choosePair_spec hc).2.1 with h1 | h1 <;> omega
  rw [step_eq_pair hc] at hs
  unfold stepPair at hs
  split_ifs at hs with h1 h2 h3 h4 h5 h6 <;> simp only [Out.next.injEq, reduceCtorEq] at hs <;> subst hs
  · by_cases hj : h x / (h y - h x) = 0
    · -- `j = 0`: this is the reflection `e_y ↦ e_y − 2 e_x`
      right; left
      have hb : betaOf κ E h x y = ev x := by
        simp only [betaOf, h1.1, zero_add, one_smul, zero_smul, add_zero]
      have ha : aOf κ E h x y = 2 := by rw [aOf, hb, dot_ev, symA_symm]; exact h1.2
      have hn : hNew κ E h x y = h y - 2 * h x := by rw [hNew, ha, hb, dot_ev]
      refine ⟨?_, by rw [hj, pdivMat_zero x y hxy, ha, hb]⟩
      have ht : 0 < h y - h x := by omega
      have := Int.ediv_add_emod (h x) (h y - h x)
      have := Int.emod_lt_of_pos (h x) ht
      rw [hj] at *; rw [hn]; omega
    · left
      exact ⟨h1.1, h1.2, hj, rfl, by omega, by
        have ht : 0 < h y - h x := by omega
        have := Int.ediv_mul_le (h x) (ne_of_gt ht)
        omega⟩
  · exact Or.inr (Or.inl ⟨h5, rfl⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega, rfl⟩)

/-- **Lemma 1.2.** No slot's height increases, and the target's height decreases strictly. -/
lemma heights_le {M : Mat n} (hs : step κ E h = .next M) :
    (∀ s, (h ᵥ* M) s ≤ h s) ∧ (h ᵥ* M) y < h y := by
  have hxy := choosePair_ne hc
  have hle : h x ≤ h y := by rcases (choosePair_spec hc).2.1 with h1 | h1 <;> omega
  have hab := hx_le_hbeta (κ := κ) hE hpos hc
  have ha1 := one_le_a (κ := κ) hE hpos hc
  have hpx := hpos x
  have hab' : h ⬝ᵥ betaOf κ E h x y ≤ aOf κ E h x y * (h ⬝ᵥ betaOf κ E h x y) := by nlinarith
  rcases step_shape hE hpos hc hs with ⟨-, -, hj, rfl, ht, hr⟩ | ⟨hn, rfl⟩ | ⟨hn, hg, rfl⟩
  · set j := h x / (h y - h x)
    have hj0 : 0 ≤ j := Int.ediv_nonneg hpx.le ht.le
    have hm := Int.ediv_mul_le (h x) (ne_of_gt ht)
    refine ⟨fun s => ?_, ?_⟩
    · rw [vecMul_col, col_pdiv x y hxy]
      split_ifs with h1 h2
      · subst h1; simp only [dotProduct_sub, dotProduct_smul, dot_ev, smul_eq_mul]; nlinarith
      · subst h2; simp only [dotProduct_add, dotProduct_smul, dot_ev, smul_eq_mul]; nlinarith
      · rw [dot_ev]
    · rw [vecMul_col, col_pdiv x y hxy, if_neg (Ne.symm hxy), if_pos rfl]
      simp only [dotProduct_add, dotProduct_smul, dot_ev, smul_eq_mul]; nlinarith
  · have key : ∀ s, (h ᵥ* colOp y (ev y - aOf κ E h x y • betaOf κ E h x y)) s =
        if s = y then hNew κ E h x y else h s := fun s => by
      rw [vecMul_col, col_colOp]
      split_ifs
      · simp only [dotProduct_sub, dotProduct_smul, dot_ev, smul_eq_mul, hNew]
      · rw [dot_ev]
    refine ⟨fun s => ?_, ?_⟩
    · rw [key]; split_ifs with h1
      · subst h1; rw [hNew]; linarith
      · exact le_refl _
    · rw [key, if_pos rfl, hNew]; linarith
  · have key : ∀ s, (h ᵥ* colOp y (-(ev y - aOf κ E h x y • betaOf κ E h x y))) s =
        if s = y then -hNew κ E h x y else h s := fun s => by
      rw [vecMul_col, col_colOp]
      split_ifs
      · simp only [dotProduct_neg, dotProduct_sub, dotProduct_smul, dot_ev, smul_eq_mul, hNew]
      · rw [dot_ev]
    have hy := hpos y
    refine ⟨fun s => ?_, ?_⟩
    · rw [key]; split_ifs with h1
      · subst h1; omega
      · exact le_refl _
    · rw [key, if_pos rfl]; omega

/-- **Lemma 4.1(b).** A step that changes no bin is an unflipped reflection of the target, with `4·a·h(β) < H`. -/
lemma small_step {M : Mat n} (hs : step κ E h = .next M) (hbin : bin ((h ᵥ* M) y) = bin (h y)) :
    M = colOp y (ev y - aOf κ E h x y • betaOf κ E h x y) ∧ 0 < hNew κ E h x y ∧
      4 * (aOf κ E h x y * (h ⬝ᵥ betaOf κ E h x y)) < h y := by
  have hxy := choosePair_ne hc
  have hpos' := heights_step hpos hs
  have hlt := (heights_le hE hpos hc hs).2
  have hpy' := hpos' y
  rcases step_shape hE hpos hc hs with ⟨-, -, hj, rfl, ht, hr⟩ | ⟨hn, rfl⟩ | ⟨hn, hg, rfl⟩
  · exfalso
    set j := h x / (h y - h x)
    have hpx := hpos x
    have hj0 : 0 ≤ j := Int.ediv_nonneg hpx.le ht.le
    have hm := Int.ediv_mul_le (h x) (ne_of_gt ht)
    have hval : (h ᵥ* pdivMat x y j) y = (j + 1) * (h y - h x) - h x := by
      rw [vecMul_col, col_pdiv x y hxy, if_neg (Ne.symm hxy), if_pos rfl]
      simp only [dotProduct_add, dotProduct_smul, dot_ev, smul_eq_mul]; ring
    rw [hval] at hbin hpy'
    have h1 : 1 ≤ j := by omega
    have : 2 * ((j + 1) * (h y - h x) - h x) ≤ h y := by nlinarith
    have := bin_lt_of_two_le (by omega) this
    omega
  · have hval : (h ᵥ* colOp y (ev y - aOf κ E h x y • betaOf κ E h x y)) y = hNew κ E h x y := by
      rw [vecMul_col, col_colOp, if_pos rfl]
      simp only [dotProduct_sub, dotProduct_smul, dot_ev, smul_eq_mul, hNew]
    rw [hval] at hbin hlt
    refine ⟨rfl, hn, ?_⟩
    have := drop_lt_of_bin_eq (by omega) hlt.le hbin
    rw [hNew] at this; linarith
  · exfalso
    have hval : (h ᵥ* colOp y (-(ev y - aOf κ E h x y • betaOf κ E h x y))) y = -hNew κ E h x y := by
      rw [vecMul_col, col_colOp, if_pos rfl]
      simp only [dotProduct_neg, dotProduct_sub, dotProduct_smul, dot_ev, smul_eq_mul, hNew]
    rw [hval] at hbin hpy'
    have := bin_lt_of_two_le (by omega) hg
    omega

end

/-- **Equal heights reject** (proof of Lemma 4.2(b)). -/
lemma eq_height_reject {E : Mat n} {h : Vec n} {x y : Fin n} (hpos : ∀ j, 0 < h j)
    (hc : choosePair E h = some (x, y)) (heq : h x = h y) : step κ E h = .reject := by
  have hR := (choosePair_spec hc).1
  have hV : elig κ E h x y x = false := by
    simp only [elig, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le]
    left; have := hpos x; omega
  have hsn : search κ E h x y = none := by
    unfold search; simp [hV]
  have hk : kOf κ E h x y = 0 := kOf_none hsn
  have hb : betaOf κ E h x y = ev x := betaOf_none hsn
  have ha : aOf κ E h x y = symA E x y := by rw [aOf, hb, dot_ev, symA_symm]
  rw [step_eq_pair hc]
  unfold stepPair
  by_cases h2 : symA E x y = 2
  · rw [if_pos ⟨hk, h2⟩, if_pos (by omega)]
  · rw [if_neg (fun h => h2 h.2)]
    have hn : hNew κ E h x y = h y - symA E x y * h x := by rw [hNew, ha, hb, dot_ev]
    have hy := hpos y
    rcases (show symA E x y = 1 ∨ 3 ≤ symA E x y by omega) with h1 | h1
    · rw [if_pos (by rw [hn, h1]; omega)]
    · rw [if_neg (by rw [hn]; nlinarith), if_neg (by rw [hn]; nlinarith), if_pos (by rw [hn]; nlinarith)]

end QuiverMutation.SimpleDesc
