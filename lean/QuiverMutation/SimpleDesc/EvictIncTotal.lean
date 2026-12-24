import QuiverMutation.SimpleDesc.EvictIncChain

/-!
# LEVICT: Theorem 7.7 (incidences of large sorts) and the incidence-limited rule (`LEVICT-PROOF.md` §7, §8.3)

* `gslot_bound`: the per-slot sum `Σ_t (D'_t + 1 + D_t + μ_t + b) ≤ (2 + b)·#groups + 26 n Z` (generic items);
* `fis_inc_le`: the incidence sum of the fold items of a run;
* `descendEv_inc_le_exact`, **`descendEv_inc_le`** (Theorem 7.7): on a valid input,
  `I ≤ ¼(826 + 440b + 46b²) n³ Z ≤ 348 b² n³ Z`, `b = ⌈log₂(2n)⌉ = Nat.clog 2 (2n)`;
* **`descendEvL3_valid`** (Corollary 8.2 on valid inputs): with the budgets `2^25 n³ Z` (events), `2^28 n³ Z`
  (admissions) and `4096 b² n³ Z` (incidences) the limited rule returns exactly the result of LEVICT.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase UGCharge EvictInc

variable {n : ℕ}

section GSum

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n} {B : ℕ}
  {I : Finset (ℕ × ℕ)} {K : ℕ × ℕ → Finset (Fin n)}

/-- Splitting a sum over the group times by slots. -/
lemma gsum_split (hg : GOK F s B I K) (g : ℕ → ℝ) :
    ∑ t ∈ (range B).filter (fun t => (gGrp F s I K t).Nonempty), g t =
      ∑ ℓ : Fin n, ∑ t ∈ (gLst F s I ℓ).filter (fun t => (gGrp F s I K t).Nonempty), g t := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun t => (ectxAt F s t).y) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun ℓ _ => sum_congr ?_ fun _ _ => rfl
  ext t
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨⟨htB, hne⟩, hy⟩
    obtain ⟨R, hR⟩ := hne
    obtain ⟨-, htL, -, -, hsl⟩ := ggrp_spec hg hR
    rw [hsl, hy] at htL
    exact ⟨htL, R, hR⟩
  · rintro ⟨htL, hne⟩
    obtain ⟨hy, -, htB⟩ := gelst_spec hg htL
    exact ⟨⟨htB, hne⟩, hy⟩

variable (hr : ERunOK U h₀ P F s)
include hr

/-- **The sum over the groups of one slot**: `Σ_t (D'_t + 1 + D_t + μ_t + b) ≤ (2 + b)·#groups + 26 n Z`. -/
theorem gslot_bound (hg : GOK F s B I K) {Z : ℕ} (hZ : ∀ k, (etraj F s 0).h k < 2 ^ Z) (b : ℕ) (ℓ : Fin n) :
    ∑ t ∈ (gLst F s I ℓ).filter (fun t => (gGrp F s I K t).Nonempty),
        ((gDd F s I K t : ℝ) + 1 + gDl F s I K t + gmu F s I K Z t + b) ≤
      (2 + b) * (((gLst F s I ℓ).filter (fun t => (gGrp F s I K t).Nonempty)).card : ℝ) + 26 * n * Z := by
  classical
  set T := (gLst F s I ℓ).filter (fun t => (gGrp F s I K t).Nonempty) with hT
  have hTL : T ⊆ gLst F s I ℓ := filter_subset _ _
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  set c1 : ℝ := ((n - 1 : ℕ) : ℝ) with hc1
  have hc1e : c1 = (n : ℝ) - 1 := by rw [hc1, Nat.cast_sub hn1, Nat.cast_one]
  have hc10 : 0 ≤ c1 := Nat.cast_nonneg _
  have hDd : ∑ t ∈ T, (gDd F s I K t : ℝ) ≤ c1 * (22 * Z) := gsum_Dd hr hg hZ ℓ
  have hmu1 : ∀ t ∈ T, gmu F s I K Z t ≤ gDl F s I K t + 1 + 2 * glam F s I t +
      (if (glater F s I t).Nonempty then 0 else (Z : ℝ)) := fun t _ => by
    unfold gmu
    split_ifs
    · linarith
    · have := gDl_nonneg hr hg t; have := glam_nonneg hr (I := I) t; linarith
  have hlast : ∑ t ∈ T, (if (glater F s I t).Nonempty then 0 else (Z : ℝ)) ≤ Z := by
    rw [← sum_filter_not_add_sum_filter T (fun t => (glater F s I t).Nonempty)]
    have e0 : ∑ t ∈ T.filter (fun t => (glater F s I t).Nonempty),
        (if (glater F s I t).Nonempty then 0 else (Z : ℝ)) = 0 :=
      sum_eq_zero fun t ht => by rw [if_pos (mem_filter.1 ht).2]
    have e1 : ∑ t ∈ T.filter (fun t => ¬ (glater F s I t).Nonempty),
        (if (glater F s I t).Nonempty then 0 else (Z : ℝ)) =
        (T.filter (fun t => ¬ (glater F s I t).Nonempty)).card * (Z : ℝ) := by
      rw [sum_congr rfl fun t ht => if_neg (mem_filter.1 ht).2, sum_const, nsmul_eq_mul]
    have hc : (T.filter (fun t => ¬ (glater F s I t).Nonempty)).card ≤ 1 :=
      (card_le_card (filter_subset_filter _ hTL)).trans (glast_card hg ℓ)
    have hc' : ((T.filter (fun t => ¬ (glater F s I t).Nonempty)).card : ℝ) ≤ 1 := by exact_mod_cast hc
    rw [e0, e1, add_zero]
    have : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
    nlinarith
  have hmu : ∑ t ∈ T, gmu F s I K Z t ≤ ∑ t ∈ T, gDl F s I K t + T.card + 2 * ∑ t ∈ T, glam F s I t + Z := by
    have := sum_le_sum hmu1
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at this
    linarith
  have hDl : ∑ t ∈ T, gDl F s I K t ≤ c1 * Z :=
    (gsum_Dl hr hg ℓ).trans (mul_le_mul_of_nonneg_left (elogb_h0_le hr hZ ℓ) hc10)
  have hlam : ∑ t ∈ T, glam F s I t ≤ n * Z := (gsum_lam hr hg ℓ T hTL).trans (eapot_le hr hZ)
  have hsplit : ∑ t ∈ T, ((gDd F s I K t : ℝ) + 1 + gDl F s I K t + gmu F s I K Z t + b) =
      ∑ t ∈ T, (gDd F s I K t : ℝ) + T.card + ∑ t ∈ T, gDl F s I K t + ∑ t ∈ T, gmu F s I K Z t +
        b * T.card := by
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]; ring
  rw [hsplit]
  rw [hc1e] at hDd hDl
  have hZ0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have hnZ : (0 : ℝ) ≤ n * Z := by positivity
  nlinarith

end GSum

section Total

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n} {B : ℕ}

variable (hr : ERunOK U h₀ P F s)
include hr

/-- **The incidence sum of the fold items** before `B`: at most
`n (1 + (b+3)/4) ((2 + b)·#groups + 26 n² Z)` for any `b` with `2n ≤ 2^b`. -/
theorem fis_inc_le {Z : ℕ} (hZ : ∀ k, (etraj F s 0).h k < 2 ^ Z) {b : ℕ} (hb : 2 * n ≤ 2 ^ b) :
    ∑ R ∈ FIs F s B, ((fK F s R).card : ℝ) ≤
      n * (1 + ((b : ℝ) + 3) / 4) * ((2 + b) *
        (((range B).filter (fun t => (gGrp F s (FIs F s B) (fK F s) t).Nonempty)).card : ℝ) + 26 * n * n * Z) := by
  classical
  have hg : GOK F s B (FIs F s B) (fK F s) := fis_gok hr
  -- by groups
  have e1 : ∑ R ∈ FIs F s B, ((fK F s R).card : ℝ) =
      ∑ t ∈ range B, ∑ R ∈ gGrp F s (FIs F s B) (fK F s) t, ((fK F s R).card : ℝ) := by
    rw [← sum_fiberwise_of_maps_to (g := gref F s (FIs F s B) (fK F s)) (t := range B)
      (fun R hR => mem_range.2 (gelst_spec hg (gref_spec hR).1).2.2)]
    rfl
  -- by labels
  have e2 : ∀ t, ∑ R ∈ gGrp F s (FIs F s B) (fK F s) t, ((fK F s R).card : ℝ) =
      ∑ i : Fin n, (((gGrp F s (FIs F s B) (fK F s) t).filter (fun R => i ∈ fK F s R)).card : ℝ) := by
    intro t
    have h1 : ∀ R, (fK F s R).card = ∑ i : Fin n, if i ∈ fK F s R then 1 else 0 := fun R => by
      rw [← card_filter, filter_mem_eq_inter, univ_inter]
    have h2 : ∀ i : Fin n, ((gGrp F s (FIs F s B) (fK F s) t).filter (fun R => i ∈ fK F s R)).card =
        ∑ R ∈ gGrp F s (FIs F s B) (fK F s) t, if i ∈ fK F s R then 1 else 0 := fun i => card_filter _ _
    have : ∑ R ∈ gGrp F s (FIs F s B) (fK F s) t, (fK F s R).card =
        ∑ i : Fin n, ((gGrp F s (FIs F s B) (fK F s) t).filter (fun R => i ∈ fK F s R)).card := by
      simp only [h1, h2]; exact sum_comm
    exact_mod_cast this
  set c : ℝ := 1 + ((b : ℝ) + 3) / 4 with hc
  have hc0 : 0 ≤ c := by positivity
  set bd : ℕ → ℝ := fun t => (gDd F s (FIs F s B) (fK F s) t : ℝ) + 1 + gDl F s (FIs F s B) (fK F s) t +
    gmu F s (FIs F s B) (fK F s) Z t + b with hbd
  have hper : ∀ t, ∑ R ∈ gGrp F s (FIs F s B) (fK F s) t, ((fK F s R).card : ℝ) ≤ n * c * bd t := by
    intro t
    rw [e2 t]
    calc _ ≤ ∑ _i : Fin n, bd t * c := sum_le_sum fun i _ => grp_label_count hr hZ hb t i
      _ = n * c * bd t := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- empty groups contribute nothing
  have e3 : ∑ t ∈ range B, ∑ R ∈ gGrp F s (FIs F s B) (fK F s) t, ((fK F s R).card : ℝ) =
      ∑ t ∈ (range B).filter (fun t => (gGrp F s (FIs F s B) (fK F s) t).Nonempty),
        ∑ R ∈ gGrp F s (FIs F s B) (fK F s) t, ((fK F s R).card : ℝ) := by
    refine (sum_filter_of_ne fun t _ hne => ?_).symm
    by_contra he
    rw [not_nonempty_iff_eq_empty.1 he, sum_empty] at hne
    exact hne rfl
  rw [e1, e3]
  set T := (range B).filter (fun t => (gGrp F s (FIs F s B) (fK F s) t).Nonempty) with hT
  calc _ ≤ ∑ t ∈ T, n * c * bd t := sum_le_sum fun t _ => hper t
    _ = n * c * ∑ ℓ : Fin n, ∑ t ∈ (gLst F s (FIs F s B) ℓ).filter
          (fun t => (gGrp F s (FIs F s B) (fK F s) t).Nonempty), bd t := by
        rw [← mul_sum, gsum_split hg]
    _ ≤ n * c * ∑ ℓ : Fin n, ((2 + b) * (((gLst F s (FIs F s B) ℓ).filter
          (fun t => (gGrp F s (FIs F s B) (fK F s) t).Nonempty)).card : ℝ) + 26 * n * Z) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun ℓ _ => gslot_bound hr hg hZ b ℓ) (by positivity)
    _ = n * c * ((2 + b) * (T.card : ℝ) + 26 * n * n * Z) := by
        have eT : (T.card : ℝ) = ∑ ℓ : Fin n, (((gLst F s (FIs F s B) ℓ).filter
            (fun t => (gGrp F s (FIs F s B) (fK F s) t).Nonempty)).card : ℝ) := by
          rw [card_eq_sum_ones, Nat.cast_sum, gsum_split hg (fun _ => ((1 : ℕ) : ℝ))]
          refine sum_congr rfl fun ℓ _ => ?_
          rw [card_eq_sum_ones, Nat.cast_sum]
        rw [eT, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end Total

/-- `b = ⌈log₂(2n)⌉`. -/
def incB (n : ℕ) : ℕ := Nat.clog 2 (2 * n)

lemma incB_spec (n : ℕ) : 2 * n ≤ 2 ^ incB n := Nat.le_pow_clog (by norm_num) _

lemma incB_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ incB n := Nat.clog_pos (by norm_num) (by omega)

/-- With `n = 0` the loop makes no call. -/
lemma loopEvCnt3_zero_dim (F : EvFuel) : ∀ (fuel : ℕ) (E : Mat 0) (h : Vec 0), loopEvCnt3 F fuel E h = 0
  | 0, _, _ => rfl
  | f + 1, E, h => by
    have hs : stepEvCnt3 F E h = 0 := by
      unfold stepEvCnt3
      rcases choosePair E h with _ | ⟨x, y⟩
      · rfl
      · exact x.elim0
    simp only [loopEvCnt3, hs, zero_add]
    split
    · exact loopEvCnt3_zero_dim F f _ _
    all_goals rfl

/-- **Theorem 7.7 (incidences of large sorts), exact form** (`LEVICT-PROOF.md` §7): for a valid input
(`Valid U h₀ P`, unit diagonal, `|h₀ j| < 2^Z`, `Z ≥ 1`, admission fuels `AdmGood F n`; any outer fuel), the sum
`I = Σ_σ |J_σ|` over the large continuing folds of the run `descendEv F U h₀ fuel` (`descendEvInc`, every affine type
counted) satisfies `4 I ≤ (826 + 440 b + 46 b²) n³ Z`, `b = ⌈log₂(2n)⌉`. (The note's constants are
`869 + 477b + 45b²`; the bookkeeping differs slightly.) -/
theorem descendEv_inc_le_exact {U : Mat n} {h₀ : Vec n} {P : Mat n} (hU : ∀ i, U i i = 1) (hV : Valid U h₀ P)
    {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z) (hZ1 : 1 ≤ Z) {F : EvFuel} (hF : AdmGood F n) (fuel : ℕ) :
    4 * descendEvInc F U h₀ fuel ≤ (826 + 440 * incB n + 46 * incB n ^ 2) * n ^ 3 * Z := by
  classical
  unfold descendEvInc descendEvCnt3
  split_ifs with hz
  · simp
  have h0 : ∀ j, h₀ j ≠ 0 := by
    intro j hj
    apply hz
    simp only [List.any_eq_true, List.mem_finRange, decide_eq_true_eq, true_and]
    exact ⟨j, hj⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; rw [loopEvCnt3_zero_dim]; simp
  haveI : NeZero n := ⟨by omega⟩
  set s₀ : OSt n := ⟨(signMat h₀)ᵀ * U * signMat h₀, h₀ ᵥ* signMat h₀, signMat h₀⟩ with hs₀
  have hr : ERunOK U h₀ P F s₀ := ⟨hU, hV, hF, finv_init hU h0⟩
  have hloop := loopEvCnt3_le_FIs hr fuel
  set B := Phi s₀.E s₀.h + 1 with hBdef
  have hval : ∀ j, (h₀ ᵥ* signMat h₀) j = |h₀ j| := fun j => by
    simp only [signMat, vecMul_diagonal]
    split_ifs with hj
    · rw [abs_of_neg hj]; ring
    · rw [abs_of_nonneg (not_lt.1 hj)]; ring
  have hZ0 : ∀ k, (etraj F s₀ 0).h k < 2 ^ Z := fun k => by
    show (h₀ ᵥ* signMat h₀) k < 2 ^ Z
    rw [hval]; exact hZ k
  -- the outer bound `B ≤ 46 n² Z`
  have hB : B ≤ 46 * n ^ 2 * Z := by
    have hb : ∀ j, bin22 ((h₀ ᵥ* signMat h₀) j) ≤ 22 * Z := fun j => by
      have := bin22_lt_Z ((finv_init hU h0).pos j) (by rw [hval]; exact hZ j)
      omega
    have hsum : ∑ j, bin22 ((h₀ ᵥ* signMat h₀) j) ≤ n * (22 * Z) := by
      calc ∑ j, bin22 ((h₀ ᵥ* signMat h₀) j) ≤ ∑ _j : Fin n, 22 * Z := sum_le_sum fun j _ => hb j
        _ = n * (22 * Z) := by simp
    have hPhi : Phi s₀.E s₀.h ≤ (n + 1) * (n * (22 * Z)) + n := by
      have hpsi := psi_le s₀.E s₀.h
      have hsum' : ∑ j, bin22 (s₀.h j) ≤ n * (22 * Z) := hsum
      have : (n + 1) * ∑ j, bin22 (s₀.h j) ≤ (n + 1) * (n * (22 * Z)) := Nat.mul_le_mul_left _ hsum'
      unfold Phi; omega
    have h1 : n ≤ n ^ 2 * Z := by nlinarith
    have h2 : 1 ≤ n ^ 2 * Z := by nlinarith
    have h3 : n * Z ≤ n ^ 2 * Z := by nlinarith
    have e : (n + 1) * (n * (22 * Z)) = 22 * (n ^ 2 * Z) + 22 * (n * Z) := by ring
    have e' : 46 * n ^ 2 * Z = 46 * (n ^ 2 * Z) := by ring
    rw [e', hBdef]
    omega
  -- the incidence sum of the fold items
  have hfin : ∑ R ∈ FIs F s₀ B, finc F s₀ R = ∑ R ∈ FIs F s₀ B, (fK F s₀ R).card :=
    sum_congr rfl fun R hR => (fis_fold hR).2.1
  have htot := fis_inc_le hr (B := B) hZ0 (incB_spec n)
  have hG : ((range B).filter (fun t => (gGrp F s₀ (FIs F s₀ B) (fK F s₀) t).Nonempty)).card ≤ B :=
    (card_filter_le _ _).trans (card_range B).le
  set X := (loopEvCnt3 F fuel s₀.E s₀.h).2.2 with hX
  have hXle : X ≤ ∑ R ∈ FIs F s₀ B, (fK F s₀ R).card := hloop.trans hfin.le
  -- real arithmetic
  set N : ℝ := (n : ℝ) with hN
  set Zr : ℝ := (Z : ℝ) with hZr
  set bb : ℝ := (incB n : ℝ) with hbb
  set Gr : ℝ := (((range B).filter (fun t => (gGrp F s₀ (FIs F s₀ B) (fK F s₀) t).Nonempty)).card : ℝ)
    with hGr
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hZ0' : (0 : ℝ) ≤ Zr := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ bb := Nat.cast_nonneg _
  have hGB : Gr ≤ 46 * N ^ 2 * Zr := by
    have h1 : Gr ≤ (B : ℝ) := by rw [hGr]; exact_mod_cast hG
    have h2 : (B : ℝ) ≤ 46 * N ^ 2 * Zr := by rw [hN, hZr]; exact_mod_cast hB
    linarith
  have hXr : (X : ℝ) ≤ ∑ R ∈ FIs F s₀ B, ((fK F s₀ R).card : ℝ) := by exact_mod_cast hXle
  have k1 : (2 + bb) * Gr ≤ (2 + bb) * (46 * N ^ 2 * Zr) := mul_le_mul_of_nonneg_left hGB (by linarith)
  have k2 : N * (1 + (bb + 3) / 4) * ((2 + bb) * Gr + 26 * N * N * Zr) ≤
      N * (1 + (bb + 3) / 4) * ((2 + bb) * (46 * N ^ 2 * Zr) + 26 * N * N * Zr) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e : 4 * (N * (1 + (bb + 3) / 4) * ((2 + bb) * (46 * N ^ 2 * Zr) + 26 * N * N * Zr)) =
      (826 + 440 * bb + 46 * bb ^ 2) * N ^ 3 * Zr := by ring
  have hfinal : (4 * X : ℝ) ≤ (826 + 440 * bb + 46 * bb ^ 2) * N ^ 3 * Zr := by
    rw [← e]; linarith
  have : ((4 * X : ℕ) : ℝ) ≤ (((826 + 440 * incB n + 46 * incB n ^ 2) * n ^ 3 * Z : ℕ) : ℝ) := by
    push_cast; rw [← hN, ← hZr, ← hbb]; exact hfinal
  exact Nat.cast_le.1 this

/-- **Theorem 7.7 (incidences of large sorts)** (`LEVICT-PROOF.md` §7): for a valid input (`Valid U h₀ P`, unit
diagonal, `|h₀ j| < 2^Z`, `Z ≥ 1`, admission fuels `AdmGood F n`; any outer fuel), the sum `I = Σ_σ |J_σ|` of the
supports of the large continuing folds of the run `descendEv F U h₀ fuel` (`descendEvInc`) is at most `348 b² n³ Z`,
`b = ⌈log₂(2n)⌉`. -/
theorem descendEv_inc_le {U : Mat n} {h₀ : Vec n} {P : Mat n} (hU : ∀ i, U i i = 1) (hV : Valid U h₀ P)
    {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z) (hZ1 : 1 ≤ Z) {F : EvFuel} (hF : AdmGood F n) (fuel : ℕ) :
    descendEvInc F U h₀ fuel ≤ 348 * incB n ^ 2 * n ^ 3 * Z := by
  have h := descendEv_inc_le_exact hU hV hZ hZ1 hF fuel
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : descendEvInc F U h₀ fuel = 0 := by simp at h; omega
    rw [this]; exact Nat.zero_le _
  have hb := incB_pos hn
  have k : 826 + 440 * incB n + 46 * incB n ^ 2 ≤ 1392 * incB n ^ 2 := by nlinarith
  have h3 : 4 * descendEvInc F U h₀ fuel ≤ 4 * (348 * incB n ^ 2 * n ^ 3 * Z) := by
    calc 4 * descendEvInc F U h₀ fuel ≤ (826 + 440 * incB n + 46 * incB n ^ 2) * n ^ 3 * Z := h
      _ ≤ (1392 * incB n ^ 2) * n ^ 3 * Z := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ k)
      _ = 4 * (348 * incB n ^ 2 * n ^ 3 * Z) := by ring
  exact Nat.le_of_mul_le_mul_left h3 (by norm_num)

/-- **The three-budget limited rule on valid inputs** (`LEVICT-PROOF.md` §8.3, Corollary 8.2): with the budgets
`N_ev = 2^25 n³ Z` (events), `N_adm = 2^28 n³ Z` (admissions) and `N_inc = 4096 b² n³ Z` (incidences of large
continuing folds, `b = ⌈log₂(2n)⌉`), LEVICT with the three counters returns exactly the result of LEVICT (and the
same counts). On every input the counters stay within the budgets (`descendEvL3_cnt_le`). -/
theorem descendEvL3_valid {U : Mat n} {h₀ : Vec n} {P : Mat n} (hU : ∀ i, U i i = 1) (hV : Valid U h₀ P)
    {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z) (hZ1 : 1 ≤ Z) {F : EvFuel} (hF : AdmGood F n) (fuel : ℕ) :
    descendEvL3Run F U h₀ fuel (2 ^ 25 * n ^ 3 * Z) (2 ^ 28 * n ^ 3 * Z) (4096 * incB n ^ 2 * n ^ 3 * Z) =
        (descendEv F U h₀ fuel, descendEvCnt3 F U h₀ fuel) ∧
      descendEvL3 F U h₀ fuel (2 ^ 25 * n ^ 3 * Z) (2 ^ 28 * n ^ 3 * Z) (4096 * incB n ^ 2 * n ^ 3 * Z) =
        descendEv F U h₀ fuel := by
  have hc := descendEv_counts_le hU hV hZ hZ1 hF fuel
  have hi := descendEv_inc_le hU hV hZ hZ1 hF fuel
  have he := descendEvCnt3_fst F U h₀ fuel
  have hfit : Fits3 (descendEvCnt3 F U h₀ fuel) (2 ^ 25 * n ^ 3 * Z) (2 ^ 28 * n ^ 3 * Z)
      (4096 * incB n ^ 2 * n ^ 3 * Z) := by
    refine ⟨?_, ?_, ?_⟩
    · have : (descendEvCnt3 F U h₀ fuel).1 = (descendEvCnt F U h₀ fuel).1 := by rw [← he]
      rw [this]; exact hc.1
    · have : (descendEvCnt3 F U h₀ fuel).2.1 = (descendEvCnt F U h₀ fuel).2 := by rw [← he]
      rw [this]; exact hc.2
    · have : 348 * incB n ^ 2 * n ^ 3 * Z ≤ 4096 * incB n ^ 2 * n ^ 3 * Z :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))
      exact hi.trans this
  have h := descendEvL3Run_fit hfit
  exact ⟨h, by unfold descendEvL3; rw [h]⟩

end QuiverMutation.SimpleDesc.Evict
