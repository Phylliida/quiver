import QuiverMutation.COQ.ProperMut

/-!
# Quivers whose underlying graph is a chordless `n`-cycle ([FN, Prop 3.1, Prop 5.6])

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604 (version of May 15, 2026).

Setting. `B : Mat n` is skew-symmetric and `w : Fin n → Fin n` is a chordless cycle through all `n`
vertices (`IsChordlessCycle B w`, so `n ≥ 3`): the undirected graph `K_Q` is the chordless `n`-cycle
`v_0 - v_1 - ⋯ - v_{n-1} - v_0` with `v_i = w i`, traversed in the direction `v_i ↦ v_{i+1}`.
`rCount B w` (resp. `lCount B w`) is the number `r` (resp. `ℓ`) of locations `i` with `v_i → v_{i+1}`
(resp. `v_i ← v_{i+1}`).

Conventions check. [FN, Def 2.10]: `wind(C, σ) = (1/n) Σ θ(σ, u_i, u_{i+1}) - ℓ`. With positions
`p_i = opos o (u_i)` in a compatible linear order, `θ(σ, u_i, u_{i+1}) = p_{i+1} - p_i + n·[p_{i+1} < p_i]`
and `Σ (p_{i+1} - p_i) = 0`, so `wind(C, σ) = #{i : p_{i+1} < p_i} - ℓ`. The library's `wind`
(`Wiggle.lean`) is the same number: `wind_eq_desc` below.

Main results.
* `fn_prop_3_1_bounds`, `fn_prop_3_1_attained`, `fn_prop_3_1_tfae` — **[FN, Prop 3.1]**.
* `fn_prop_5_6` — **[FN, Prop 5.6], corrected**: a vertex `v_i` with `v_{i-1} → v_i` is proper in the
  wiggle class when `wind < r - 1`; one with `v_{i-1} ← v_i` when `wind > 1 - ℓ`; if `wind = r - 1`
  (resp. `wind = 1 - ℓ`), every `v_i` with `v_{i-1} → v_i → v_{i+1}` (resp. `v_{i-1} ← v_i ← v_{i+1}`) is
  not proper in the wiggle class.
* `fn_prop_5_6_as_printed_false` — each of the four claims of [FN, Prop 5.6] as printed (with the arrow
  conditions as in the source) fails for an oriented `3`-cycle.
-/

namespace QuiverMutation.COQ2

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-- `r`: the number of locations `i` with an arrow `v_i → v_{i+1}`. -/
def rCount (B : Mat n) (w : Fin n → Fin n) : ℕ :=
  (Finset.univ.filter fun i => 0 < B (w i) (w (finRotate n i))).card

/-- `ℓ`: the number of locations `i` with an arrow `v_i ← v_{i+1}`. -/
def lCount (B : Mat n) (w : Fin n → Fin n) : ℕ :=
  (Finset.univ.filter fun i => B (w i) (w (finRotate n i)) < 0).card

/-- The number of locations `i` where the position decreases from `v_i` to `v_{i+1}`. -/
def descCount (o : Equiv.Perm (Fin n)) (w : Fin n → Fin n) : ℕ :=
  (Finset.univ.filter fun i => opos o (w (finRotate n i)) < opos o (w i)).card

/-- `(Q, σ)` allows no wiggles: any two cyclically consecutive vertices are joined by an arrow. -/
def NoWiggle (B : Mat n) (o : Equiv.Perm (Fin n)) : Prop := ∀ a, B (o a) (o (finRotate n a)) ≠ 0

lemma rCount_add_lCount {B : Mat n} {w : Fin n → Fin n} (hw : IsChordlessCycle B w) :
    rCount B w + lCount B w = n := by
  unfold rCount lCount
  rw [← Finset.card_union_of_disjoint]
  · have : (Finset.univ.filter fun i => 0 < B (w i) (w (finRotate n i))) ∪
        (Finset.univ.filter fun i => B (w i) (w (finRotate n i)) < 0) = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]; intro i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have := hw.adj i
      omega
    rw [this, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.disjoint_filter]; intro i _ h1 h2; omega

lemma finRotate_ne_self (h3 : 3 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro h
  rw [finRotate_apply] at h
  have h1 : (i + 1 : Fin (m + 1)) - i = 0 := by rw [h]; simp
  rw [add_sub_cancel_left] at h1
  have := congrArg Fin.val h1
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- The summand of the winding number at location `i`. -/
lemma eta_cycle {B : Mat n} {w : Fin n → Fin n} (hw : IsChordlessCycle B w) (o : Equiv.Perm (Fin n))
    (i : Fin n) :
    eta B o (w i) (w (finRotate n i)) =
      (if opos o (w (finRotate n i)) < opos o (w i) then 1 else 0) -
        (if B (w i) (w (finRotate n i)) < 0 then 1 else 0) := by
  have hadj := hw.adj i
  have hne : w i ≠ w (finRotate n i) := fun h => by
    have := hw.inj h
    exact finRotate_ne_self hw.three i this.symm
  have hp := opos_injective' o hne
  unfold eta
  split_ifs <;> omega

/-- **The library's winding number is FN's**: `wind = #descents - ℓ`. -/
theorem wind_eq_desc {B : Mat n} {w : Fin n → Fin n} (hw : IsChordlessCycle B w)
    (o : Equiv.Perm (Fin n)) : wind B o w = (descCount o w : ℤ) - lCount B w := by
  rw [wind_eq_sum_eta, Finset.sum_congr rfl (fun i _ => eta_cycle hw o i), Finset.sum_sub_distrib]
  unfold descCount lCount
  simp [Finset.sum_boole]

/-! ### Counting descents -/

lemma sum_pos_diff (o : Equiv.Perm (Fin n)) (w : Fin n → Fin n) :
    ∑ i, ((opos o (w (finRotate n i)) : ℤ) - opos o (w i)) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Equiv.sum_comp (finRotate n) (fun i => (opos o (w i) : ℤ))

lemma opos_ne_next {B : Mat n} {w : Fin n → Fin n} (hw : IsChordlessCycle B w)
    (o : Equiv.Perm (Fin n)) (i : Fin n) : opos o (w (finRotate n i)) ≠ opos o (w i) :=
  opos_injective' o fun h => finRotate_ne_self hw.three i (hw.inj h)

/-- The nonnegative defect `d_i - 1 + n·[descent at i]`. -/
lemma defect_nonneg {B : Mat n} {w : Fin n → Fin n} (hw : IsChordlessCycle B w)
    (o : Equiv.Perm (Fin n)) (i : Fin n) :
    0 ≤ ((opos o (w (finRotate n i)) : ℤ) - opos o (w i)) - 1 +
      n * (if opos o (w (finRotate n i)) < opos o (w i) then 1 else 0) := by
  have h1 := opos_ne_next hw o i
  have h2 := opos_lt o (w i); have h3 := opos_lt o (w (finRotate n i))
  split_ifs <;> push_cast <;> omega

lemma defect'_nonneg {B : Mat n} {w : Fin n → Fin n} (hw : IsChordlessCycle B w)
    (o : Equiv.Perm (Fin n)) (i : Fin n) :
    0 ≤ -((opos o (w (finRotate n i)) : ℤ) - opos o (w i)) - 1 +
      n * (if opos o (w (finRotate n i)) < opos o (w i) then 0 else 1) := by
  have h1 := opos_ne_next hw o i
  have h2 := opos_lt o (w i); have h3 := opos_lt o (w (finRotate n i))
  split_ifs <;> push_cast <;> omega

lemma sum_defect (o : Equiv.Perm (Fin n)) (w : Fin n → Fin n) :
    ∑ i, (((opos o (w (finRotate n i)) : ℤ) - opos o (w i)) - 1 +
      n * (if opos o (w (finRotate n i)) < opos o (w i) then 1 else 0)) =
      n * (descCount o w : ℤ) - n := by
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_pos_diff, ← Finset.mul_sum]
  unfold descCount
  simp [Finset.sum_boole]; ring

lemma sum_defect' (o : Equiv.Perm (Fin n)) (w : Fin n → Fin n) :
    ∑ i, (-((opos o (w (finRotate n i)) : ℤ) - opos o (w i)) - 1 +
      n * (if opos o (w (finRotate n i)) < opos o (w i) then 0 else 1)) =
      n * (n - descCount o w : ℤ) - n := by
  have hc : ((Finset.univ.filter fun i => ¬ opos o (w (finRotate n i)) < opos o (w i)).card : ℤ) =
      n - descCount o w := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i => opos o (w (finRotate n i)) < opos o (w i))
    rw [Finset.card_univ, Fintype.card_fin] at this
    unfold descCount; omega
  have : ∑ i : Fin n, ((n : ℤ) * (if opos o (w (finRotate n i)) < opos o (w i) then 0 else 1)) =
      n * (n - descCount o w) := by
    rw [← Finset.mul_sum, ← hc]
    congr 1
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, sum_pos_diff, this]
  simp; ring

lemma one_le_descCount {B : Mat n} {w : Fin n → Fin n} (hw : IsChordlessCycle B w)
    (o : Equiv.Perm (Fin n)) : 1 ≤ descCount o w := by
  have h := sum_defect o w
  have hn : (0 : ℤ) ≤ n * (descCount o w : ℤ) - n :=
    h ▸ Finset.sum_nonneg fun i _ => defect_nonneg hw o i
  have h3 := hw.three
  by_contra hc
  have : descCount o w = 0 := by omega
  rw [this] at hn; push_cast at hn; omega

lemma descCount_le {B : Mat n} {w : Fin n → Fin n} (hw : IsChordlessCycle B w)
    (o : Equiv.Perm (Fin n)) : descCount o w + 1 ≤ n := by
  have h := sum_defect' o w
  have hn : (0 : ℤ) ≤ n * (n - descCount o w : ℤ) - n :=
    h ▸ Finset.sum_nonneg fun i _ => defect'_nonneg hw o i
  have h3 := hw.three
  have hle : descCount o w ≤ n := by
    unfold descCount
    exact (Finset.card_filter_le _ _).trans (by simp)
  by_contra hc
  have : descCount o w = n := by omega
  rw [this] at hn; simp at hn; omega

/-- **[FN, Prop 3.1], bounds**: `1 - ℓ ≤ wind(Q, σ) ≤ r - 1`. -/
theorem fn_prop_3_1_bounds {B : Mat n} {w : Fin n → Fin n} (hw : IsChordlessCycle B w)
    (o : Equiv.Perm (Fin n)) :
    1 - (lCount B w : ℤ) ≤ wind B o w ∧ wind B o w ≤ (rCount B w : ℤ) - 1 := by
  rw [wind_eq_desc hw]
  have h1 := one_le_descCount hw o
  have h2 := descCount_le hw o
  have h3 := rCount_add_lCount hw
  constructor <;> omega

/-! ### Extreme winding numbers -/

lemma fin_induct {m : ℕ} (P : Fin (m + 1) → Prop) (h0 : P 0) (hs : ∀ a, P a → P (a + 1)) :
    ∀ a, P a := fun a =>
  Fin.induction h0 (fun i hi => by rw [← Fin.coeSucc_eq_succ]; exact hs _ hi) a

lemma val_add_one_lt_iff {m : ℕ} (hm : 1 ≤ m) (x : Fin (m + 1)) :
    (x + 1).val < x.val ↔ x = Fin.last m := by
  rw [Fin.val_add_one]
  by_cases h : x = Fin.last m
  · rw [if_pos h]; have : x.val = m := by rw [h, Fin.val_last]
    simp only [h, iff_true]; omega
  · rw [if_neg h]; simp only [h, iff_false]; omega

lemma not_val_lt_add_one_iff {m : ℕ} (x : Fin (m + 1)) :
    ¬ x.val < (x + 1).val ↔ x = Fin.last m := by
  rw [Fin.val_add_one]
  by_cases h : x = Fin.last m
  · rw [if_pos h]; simp only [h, iff_true]; omega
  · rw [if_neg h]; simp only [h, iff_false]; omega

lemma two_ne_zero_fin {m : ℕ} (hm : 2 ≤ m) : (1 + 1 : Fin (m + 1)) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_one', Nat.one_mod_eq_one.2 (by omega), Fin.val_zero] at this
  rw [Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- A descent count `1` forces `o.symm (w (i+1)) = o.symm (w i) + 1` for all `i`. -/
lemma cpos_succ_of_desc_one {m : ℕ} {B : Mat (m + 1)} {w : Fin (m + 1) → Fin (m + 1)}
    (hw : IsChordlessCycle B w) (o : Equiv.Perm (Fin (m + 1))) (h : descCount o w = 1) (i : Fin (m + 1)) :
    o.symm (w (i + 1)) = o.symm (w i) + 1 := by
  have hs := sum_defect o w
  rw [h] at hs; simp only [Nat.cast_one, mul_one, sub_self] at hs
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => defect_nonneg hw o i)).1 hs i
    (Finset.mem_univ _)
  have hne := opos_ne_next hw o i
  rw [finRotate_apply] at hz hne
  simp only [opos] at hz hne
  apply Fin.ext
  rw [Fin.val_add_one]
  have h1 := (o.symm (w i)).isLt; have h2 := (o.symm (w (i + 1))).isLt
  by_cases hd : (o.symm (w (i + 1))).val < (o.symm (w i)).val
  · rw [if_pos hd] at hz
    by_cases hl : o.symm (w i) = Fin.last m
    · rw [if_pos hl]; have : (o.symm (w i)).val = m := by rw [hl, Fin.val_last]
      push_cast at hz; omega
    · rw [if_neg hl]; have : (o.symm (w i)).val ≠ m := fun e => hl (Fin.ext (by simpa using e))
      push_cast at hz; omega
  · rw [if_neg hd] at hz
    by_cases hl : o.symm (w i) = Fin.last m
    · rw [if_pos hl]; have : (o.symm (w i)).val = m := by rw [hl, Fin.val_last]
      push_cast at hz; omega
    · rw [if_neg hl]; push_cast at hz; omega

/-- A descent count `n - 1` forces `o.symm (w (i+1)) + 1 = o.symm (w i)` for all `i`. -/
lemma cpos_pred_of_desc {m : ℕ} {B : Mat (m + 1)} {w : Fin (m + 1) → Fin (m + 1)}
    (hw : IsChordlessCycle B w) (o : Equiv.Perm (Fin (m + 1))) (h : descCount o w = m) (i : Fin (m + 1)) :
    o.symm (w (i + 1)) + 1 = o.symm (w i) := by
  have hs := sum_defect' o w
  rw [h] at hs; push_cast at hs; simp only [add_sub_cancel_left, mul_one, sub_self] at hs
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => defect'_nonneg hw o i)).1 hs i
    (Finset.mem_univ _)
  have hne := opos_ne_next hw o i
  rw [finRotate_apply] at hz hne
  simp only [opos] at hz hne
  apply Fin.ext
  rw [Fin.val_add_one]
  have h1 := (o.symm (w i)).isLt; have h2 := (o.symm (w (i + 1))).isLt
  by_cases hd : (o.symm (w (i + 1))).val < (o.symm (w i)).val
  · rw [if_pos hd] at hz
    by_cases hl : o.symm (w (i + 1)) = Fin.last m
    · rw [if_pos hl]; have : (o.symm (w (i + 1))).val = m := by rw [hl, Fin.val_last]
      push_cast at hz; omega
    · rw [if_neg hl]; push_cast at hz; omega
  · rw [if_neg hd] at hz
    by_cases hl : o.symm (w (i + 1)) = Fin.last m
    · rw [if_pos hl]; have : (o.symm (w (i + 1))).val = m := by rw [hl, Fin.val_last]
      push_cast at hz; omega
    · rw [if_neg hl]; have : (o.symm (w (i + 1))).val ≠ m := fun e => hl (Fin.ext (by simpa using e))
      push_cast at hz; omega

/-- `wind = 1 - ℓ` forces the cyclic ordering `(v_1, v_2, …, v_n)`. -/
lemma fwd_of_desc_one {m : ℕ} {B : Mat (m + 1)} {w : Fin (m + 1) → Fin (m + 1)}
    (hw : IsChordlessCycle B w) (o : Equiv.Perm (Fin (m + 1))) (h : descCount o w = 1) :
    ∃ c, ∀ a, o a = w (a + c) := by
  have hrec := cpos_succ_of_desc_one hw o h
  have hQ : ∀ i, o.symm (w i) = o.symm (w 0) + i :=
    fin_induct (fun i => o.symm (w i) = o.symm (w 0) + i) (by simp) fun a ha => by
      show o.symm (w (a + 1)) = o.symm (w 0) + (a + 1)
      rw [hrec, ha, add_assoc]
  refine ⟨-o.symm (w 0), fun a => ?_⟩
  have := hQ (a + -o.symm (w 0))
  rw [show o.symm (w 0) + (a + -o.symm (w 0)) = a by abel] at this
  exact ((Equiv.symm_apply_eq o).1 this).symm

/-- `wind = r - 1` forces the cyclic ordering `(v_n, v_{n-1}, …, v_1)`. -/
lemma bwd_of_desc {m : ℕ} {B : Mat (m + 1)} {w : Fin (m + 1) → Fin (m + 1)}
    (hw : IsChordlessCycle B w) (o : Equiv.Perm (Fin (m + 1))) (h : descCount o w = m) :
    ∃ c, ∀ a, o a = w (c - a) := by
  have hrec := cpos_pred_of_desc hw o h
  have hQ : ∀ i, o.symm (w i) = o.symm (w 0) - i :=
    fin_induct (fun i => o.symm (w i) = o.symm (w 0) - i) (by simp) fun a ha => by
      show o.symm (w (a + 1)) = o.symm (w 0) - (a + 1)
      rw [eq_sub_of_add_eq ((hrec a).trans ha)]; abel
  refine ⟨o.symm (w 0), fun a => ?_⟩
  have := hQ (o.symm (w 0) - a)
  rw [sub_sub_cancel] at this
  exact ((Equiv.symm_apply_eq o).1 this).symm

lemma desc_of_fwd {m : ℕ} (hm : 1 ≤ m) {w : Fin (m + 1) → Fin (m + 1)} {o : Equiv.Perm (Fin (m + 1))}
    {c : Fin (m + 1)} (hc : ∀ a, o a = w (a + c)) : descCount o w = 1 := by
  have hQ : ∀ i, o.symm (w i) = i - c := fun i => by
    rw [Equiv.symm_apply_eq, hc, sub_add_cancel]
  unfold descCount
  rw [Finset.card_eq_one]
  refine ⟨Fin.last m + c, ?_⟩
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, opos, hQ,
    finRotate_apply]
  rw [show i + 1 - c = (i - c) + 1 by abel, val_add_one_lt_iff hm, sub_eq_iff_eq_add]

lemma desc_of_bwd {m : ℕ} (hm : 1 ≤ m) {w : Fin (m + 1) → Fin (m + 1)} {o : Equiv.Perm (Fin (m + 1))}
    {c : Fin (m + 1)} (hc : ∀ a, o a = w (c - a)) : descCount o w = m := by
  have hQ : ∀ i, o.symm (w i) = c - i := fun i => by
    rw [Equiv.symm_apply_eq, hc, sub_sub_cancel]
  have hcount := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin (m + 1) => opos o (w (finRotate (m + 1) i)) < opos o (w i))
  have h1 : (Finset.univ.filter fun i : Fin (m + 1) =>
      ¬ opos o (w (finRotate (m + 1) i)) < opos o (w i)).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨c - 1 - Fin.last m, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, opos, hQ,
      finRotate_apply]
    rw [show c - i = (c - (i + 1)) + 1 by abel, not_val_lt_add_one_iff]
    constructor
    · intro h; rw [sub_eq_iff_eq_add.1 h]; abel
    · intro h; rw [h]; abel
  rw [Finset.card_univ, Fintype.card_fin, h1] at hcount
  unfold descCount; omega

/-- Two vertices of the cycle are joined only if they are consecutive. -/
lemma adj_cases {B : Mat n} (hB : IsSkew B) {w : Fin n → Fin n} (hw : IsChordlessCycle B w)
    {i j : Fin n} (h : B (w i) (w j) ≠ 0) : j = finRotate n i ∨ i = finRotate n j := by
  by_contra hc
  push_neg at hc
  by_cases hij : i = j
  · subst hij; exact h (by have := hB (w i) (w i); omega)
  · exact h (hw.chordless i j hij hc.1 hc.2)

/-- No wiggles forces one of the two cyclic orderings along the cycle. -/
lemma cyc_of_noWiggle {m : ℕ} {B : Mat (m + 1)} (hB : IsSkew B) {w : Fin (m + 1) → Fin (m + 1)}
    (hw : IsChordlessCycle B w) {o : Equiv.Perm (Fin (m + 1))} (h : NoWiggle B o) :
    (∃ c, ∀ a, o a = w (c - a)) ∨ (∃ c, ∀ a, o a = w (a + c)) := by
  have hbij : Function.Bijective w := (Finite.injective_iff_bijective).1 hw.inj
  set W := Equiv.ofBijective w hbij
  set F : Fin (m + 1) → Fin (m + 1) := fun a => W.symm (o a)
  have hF : ∀ a, w (F a) = o a := fun a => W.apply_symm_apply (o a)
  have hFinj : Function.Injective F := fun a b e => o.injective (W.symm.injective e)
  have hm : 2 ≤ m := by have := hw.three; omega
  have hstep : ∀ a : Fin (m + 1), F (a + 1) = F a + 1 ∨ F a = F (a + 1) + 1 := fun a => by
    have := h a
    rw [← hF, ← hF, finRotate_apply] at this
    have := adj_cases hB hw this
    rwa [finRotate_apply, finRotate_apply] at this
  have h2 : ∀ a : Fin (m + 1), a + 1 + 1 ≠ a := fun a e => by
    have := two_ne_zero_fin hm
    apply this
    have h' : a + (1 + 1) = a + 0 := by rw [← add_assoc, e, add_zero]
    exact add_left_cancel h'
  have hdir : ∀ a : Fin (m + 1), (F (a + 1) = F a + 1 ↔ F 1 = F 0 + 1) := by
    have hpres : ∀ a : Fin (m + 1), (F (a + 1) = F a + 1 ↔ F (a + 1 + 1) = F (a + 1) + 1) :=
      fun a => by
      constructor
      · intro h1
        rcases hstep (a + 1) with h3 | h3
        · exact h3
        · exfalso; apply h2 a
          rw [h1] at h3; exact hFinj (add_right_cancel h3).symm
      · intro h1
        rcases hstep a with h3 | h3
        · exact h3
        · exfalso; exact h2 a (hFinj (h1.trans h3.symm))
    intro a
    refine fin_induct (fun a : Fin (m + 1) => F (a + 1) = F a + 1 ↔ F 1 = F 0 + 1) (by simp) ?_ a
    intro b hb
    rw [← hpres b, hb]
  by_cases h0 : F 1 = F 0 + 1
  · right
    have hQ : ∀ a : Fin (m + 1), F a = F 0 + a :=
      fin_induct (fun a : Fin (m + 1) => F a = F 0 + a) (by simp) fun a ha => by
        show F (a + 1) = F 0 + (a + 1)
        rw [(hdir a).2 h0, ha, add_assoc]
    exact ⟨F 0, fun a => by rw [← hF, hQ, add_comm (F 0) a]⟩
  · left
    have hrec : ∀ a : Fin (m + 1), F a = F (a + 1) + 1 := fun a => by
      rcases hstep a with h3 | h3
      · exact absurd ((hdir a).1 h3) h0
      · exact h3
    have hQ : ∀ a : Fin (m + 1), F a = F 0 - a :=
      fin_induct (fun a : Fin (m + 1) => F a = F 0 - a) (by simp) fun a ha => by
        show F (a + 1) = F 0 - (a + 1)
        have := hrec a; rw [ha] at this
        rw [eq_sub_of_add_eq this.symm]; abel
    exact ⟨F 0, fun a => by rw [← hF, hQ]⟩

lemma noWiggle_of_cyc {B : Mat n} (hB : IsSkew B) {w : Fin n → Fin n} (hw : IsChordlessCycle B w)
    {o : Equiv.Perm (Fin n)}
    (h : (∃ c, ∀ a, o a = w (c - a)) ∨ (∃ c, ∀ a, o a = w (a + c))) : NoWiggle B o := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hw.three; omega⟩
  intro a
  rw [finRotate_apply]
  rcases h with ⟨c, hc⟩ | ⟨c, hc⟩
  · rw [hc, hc]
    have := hw.adj (c - (a + 1))
    rw [finRotate_apply, show c - (a + 1) + 1 = c - a by abel] at this
    rw [hB]; exact neg_ne_zero.2 this
  · rw [hc, hc]
    have := hw.adj (a + c)
    rwa [finRotate_apply, show a + c + 1 = a + 1 + c by abel] at this

/-- `wind = 1 - ℓ` iff the cyclic ordering is `σ_→ = (v_1, v_2, …, v_n)`. -/
theorem wind_eq_one_sub_iff {B : Mat n} {w : Fin n → Fin n} (hw : IsChordlessCycle B w)
    (o : Equiv.Perm (Fin n)) :
    wind B o w = 1 - (lCount B w : ℤ) ↔ ∃ c, ∀ a, o a = w (a + c) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hw.three; omega⟩
  have hm : 2 ≤ m := by have := hw.three; omega
  rw [wind_eq_desc hw]
  constructor
  · intro h; exact fwd_of_desc_one hw o (by omega)
  · rintro ⟨c, hc⟩; rw [desc_of_fwd (by omega) hc]; simp

/-- `wind = r - 1` iff the cyclic ordering is `σ_← = (v_n, v_{n-1}, …, v_1)`. -/
theorem wind_eq_r_sub_iff {B : Mat n} {w : Fin n → Fin n} (hw : IsChordlessCycle B w)
    (o : Equiv.Perm (Fin n)) :
    wind B o w = (rCount B w : ℤ) - 1 ↔ ∃ c, ∀ a, o a = w (c - a) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hw.three; omega⟩
  have hm : 2 ≤ m := by have := hw.three; omega
  have hrl := rCount_add_lCount hw
  rw [wind_eq_desc hw]
  constructor
  · intro h; exact bwd_of_desc hw o (by omega)
  · rintro ⟨c, hc⟩; rw [desc_of_bwd (by omega) hc]; omega

/-- **[FN, Prop 3.1], equivalences.** For a cyclic ordering `σ` of `Q` the following are equivalent:
(a) `(Q, σ)` allows no wiggles; (b) `wind(Q, σ) ∈ {1 - ℓ, r - 1}`; (c) `σ = (v_n, v_{n-1}, …, v_1)` or
`σ = (v_1, v_2, …, v_n)` (a linear order `o` is compatible with `(v_1, …, v_n)` iff
`o a = v_{a + c}` for some `c`, and with `(v_n, …, v_1)` iff `o a = v_{c - a}` for some `c`). -/
theorem fn_prop_3_1_tfae {B : Mat n} (hB : IsSkew B) {w : Fin n → Fin n} (hw : IsChordlessCycle B w)
    (o : Equiv.Perm (Fin n)) :
    (NoWiggle B o ↔ (wind B o w = 1 - (lCount B w : ℤ) ∨ wind B o w = (rCount B w : ℤ) - 1)) ∧
    ((wind B o w = 1 - (lCount B w : ℤ) ∨ wind B o w = (rCount B w : ℤ) - 1) ↔
      ((∃ c, ∀ a, o a = w (c - a)) ∨ (∃ c, ∀ a, o a = w (a + c)))) := by
  have hbc : (wind B o w = 1 - (lCount B w : ℤ) ∨ wind B o w = (rCount B w : ℤ) - 1) ↔
      ((∃ c, ∀ a, o a = w (c - a)) ∨ (∃ c, ∀ a, o a = w (a + c))) := by
    rw [wind_eq_one_sub_iff hw, wind_eq_r_sub_iff hw, or_comm]
  refine ⟨?_, hbc⟩
  rw [hbc]
  constructor
  · intro h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hw.three; omega⟩
    exact cyc_of_noWiggle hB hw h
  · exact noWiggle_of_cyc hB hw

/-! ### The orders `σ_k` with every intermediate winding number -/

/-- Key of `σ_k = (v_k, v_{k-1}, …, v_1, v_{k+1}, …, v_n)`: index `0` (that is `v_n`) last, then. -/
def famKey (k : ℕ) (j : Fin n) : ℕ :=
  if j.val = 0 then n - 1 else if j.val ≤ k then k - j.val else j.val - 1

lemma famKey_injective {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ n) :
    Function.Injective (famKey (n := n) k) := by
  intro i j h
  have hi := i.isLt; have hj := j.isLt
  apply Fin.ext
  unfold famKey at h
  split_ifs at h <;> omega

/-- The linear order `σ_k` shifted by `s`: vertex `v_j` gets the key of index `j - s`. -/
noncomputable def famO {m : ℕ} (w : Fin (m + 1) → Fin (m + 1)) (hinj : Function.Injective w) (k : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ m + 1) (s : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) :=
  ofKey (fun v => famKey k ((Equiv.ofBijective w (Finite.injective_iff_bijective.1 hinj)).symm v - s))
    (by
      intro x y h
      simp only at h
      have h' := famKey_injective hk1 hk2 h
      rw [sub_left_inj] at h'
      exact (Equiv.ofBijective w _).symm.injective h')

lemma famO_lt_iff {m : ℕ} {w : Fin (m + 1) → Fin (m + 1)} (hinj : Function.Injective w) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ m + 1) (s i j : Fin (m + 1)) :
    opos (famO w hinj k hk1 hk2 s) (w i) < opos (famO w hinj k hk1 hk2 s) (w j) ↔
      famKey k (i - s) < famKey k (j - s) := by
  unfold famO
  rw [opos_ofKey_lt_iff]
  have e : ∀ x, (Equiv.ofBijective w (Finite.injective_iff_bijective.1 hinj)).symm (w x) = x :=
    fun x => (Equiv.ofBijective w _).symm_apply_apply x
  rw [e, e]

lemma famKey_succ_lt_iff {m : ℕ} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ m + 1) (t : Fin (m + 1)) :
    famKey k (t + 1) < famKey k t ↔ t.val < k := by
  have ht := t.isLt
  by_cases hl : t = Fin.last m
  · have h1 : (t + 1).val = 0 := by rw [hl]; simp
    have hv : t.val = m := by rw [hl, Fin.val_last]
    clear hl
    simp only [famKey, h1]; split_ifs <;> first | omega | contradiction
  · have h1 : (t + 1).val = t.val + 1 := Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hl)
    have : t.val ≠ m := fun e => hl (Fin.ext (by simpa using e))
    clear hl
    simp only [famKey, h1]; split_ifs <;> first | omega | contradiction

lemma descCount_famO {m : ℕ} {w : Fin (m + 1) → Fin (m + 1)} (hinj : Function.Injective w) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ m + 1) (s : Fin (m + 1)) :
    descCount (famO w hinj k hk1 hk2 s) w = k := by
  unfold descCount
  simp only [finRotate_apply, famO_lt_iff]
  have : ∀ i : Fin (m + 1), i + 1 - s = (i - s) + 1 := fun i => by abel
  simp only [this, famKey_succ_lt_iff hk1 hk2]
  rw [Finset.card_filter]
  rw [show (∑ i : Fin (m + 1), if (i - s).val < k then 1 else 0) =
      ∑ i : Fin (m + 1), if i.val < k then 1 else 0 from
    Equiv.sum_comp (Equiv.subRight s) (fun t : Fin (m + 1) => if t.val < k then 1 else 0)]
  rw [← Finset.card_filter, Fin.card_filter_val_lt]
  omega

/-- **[FN, Prop 3.1], attainment**: every integer between `1 - ℓ` and `r - 1` is the winding
number of some cyclic ordering. -/
theorem fn_prop_3_1_attained {B : Mat n} {w : Fin n → Fin n} (hw : IsChordlessCycle B w) (x : ℤ)
    (h1 : 1 - (lCount B w : ℤ) ≤ x) (h2 : x ≤ (rCount B w : ℤ) - 1) :
    ∃ o : Equiv.Perm (Fin n), wind B o w = x := by
  have hrl := rCount_add_lCount hw
  have hk1 : 1 ≤ (x + lCount B w).toNat := by omega
  have hk2 : (x + lCount B w).toNat + 1 ≤ n := by omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hw.three; omega⟩
  refine ⟨famO w hw.inj _ hk1 hk2 0, ?_⟩
  rw [wind_eq_desc hw, descCount_famO]
  omega

/-! ### Wiggle classes of `n`-cycle COQs are determined by the winding number -/

/-- For a quiver whose underlying graph is the chordless `n`-cycle `w`, two cyclic orderings with the
same winding number of `w` are wiggle equivalent ([FN, Thm 2.14] in this case, with an explicit
potential). -/
theorem wEquiv_of_wind_eq {B : Mat n} (hB : IsSkew B) {w : Fin n → Fin n} (hw : IsChordlessCycle B w)
    {o o' : Equiv.Perm (Fin n)} (h : wind B o w = wind B o' w) : WEquiv B o o' := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hw.three; omega⟩
  have hbij : Function.Bijective w := (Finite.injective_iff_bijective).1 hw.inj
  set W := Equiv.ofBijective w hbij
  set f : Fin (m + 1) → ℤ := fun i => eta B o' (w i) (w (i + 1)) - eta B o (w i) (w (i + 1))
  set f' : ℕ → ℤ := fun j => if hj : j < m + 1 then f ⟨j, hj⟩ else 0
  have hsum : ∑ j ∈ Finset.range (m + 1), f' j = 0 := by
    rw [← Fin.sum_univ_eq_sum_range f']
    simp only [f', Fin.is_lt, dif_pos, Fin.eta]
    show ∑ i : Fin (m + 1), (eta B o' (w i) (w (i + 1)) - eta B o (w i) (w (i + 1))) = 0
    rw [Finset.sum_sub_distrib]
    have e1 := wind_eq_sum_eta B o w; have e2 := wind_eq_sum_eta B o' w
    simp only [finRotate_apply] at e1 e2
    rw [← e1, ← e2, h, sub_self]
  set g : Fin (m + 1) → ℤ := fun v => -∑ j ∈ Finset.range (W.symm v).val, f' j
  have hWw : ∀ a, W.symm (w a) = a := fun a => W.symm_apply_apply a
  have hW : ∀ v, w (W.symm v) = v := fun v => W.apply_symm_apply v
  have key : ∀ a : Fin (m + 1),
      eta B o' (w a) (w (a + 1)) - eta B o (w a) (w (a + 1)) = g (w a) - g (w (a + 1)) := by
    intro a
    show f a = _
    simp only [g, hWw, Fin.val_add_one]
    by_cases hl : a = Fin.last m
    · rw [if_pos hl, Finset.range_zero, Finset.sum_empty, neg_zero, sub_zero]
      have hv : a.val = m := by rw [hl, Fin.val_last]
      rw [Finset.sum_range_succ] at hsum
      have : f' m = f a := by
        simp only [f', dif_pos (show m < m + 1 by omega)]; congr 1; exact Fin.ext hv.symm
      rw [hv]; linarith
    · rw [if_neg hl, Finset.sum_range_succ]
      have : f' a.val = f a := by simp only [f', dif_pos a.isLt, Fin.eta]
      rw [this]; ring
  refine wEquiv_of_pot hB (g := g) fun v x hvx => ?_
  rw [← hW v, ← hW x] at hvx ⊢
  rcases adj_cases hB hw hvx with e | e <;> rw [finRotate_apply] at e
  · rw [e]; exact key _
  · rw [e, eta_anti hB o', eta_anti hB o]
    have := key (W.symm x); linarith

/-! ### Proper vertices ([FN, Prop 5.6], corrected) -/

lemma finRotate_symm_apply' {m : ℕ} (i : Fin (m + 1)) : (finRotate (m + 1)).symm i = i - 1 := by
  rw [Equiv.symm_apply_eq, finRotate_apply, sub_add_cancel]

/-- The neighbours of `v_s` are `v_{s+1}` and `v_{s-1}`. -/
lemma nbr_cases {m : ℕ} {B : Mat (m + 1)} (hB : IsSkew B) {w : Fin (m + 1) → Fin (m + 1)}
    (hw : IsChordlessCycle B w) {x : Fin (m + 1)} (s : Fin (m + 1)) (h : B x (w s) ≠ 0) :
    x = w (s + 1) ∨ x = w (s - 1) := by
  have hbij : Function.Bijective w := (Finite.injective_iff_bijective).1 hw.inj
  obtain ⟨j, rfl⟩ := hbij.2 x
  rcases adj_cases hB hw h with e | e <;> rw [finRotate_apply] at e
  · right; rw [e, add_sub_cancel_right]
  · left; rw [e]

lemma nbr_cases' {m : ℕ} {B : Mat (m + 1)} (hB : IsSkew B) {w : Fin (m + 1) → Fin (m + 1)}
    (hw : IsChordlessCycle B w) {y : Fin (m + 1)} (s : Fin (m + 1)) (h : B (w s) y ≠ 0) :
    y = w (s + 1) ∨ y = w (s - 1) :=
  nbr_cases hB hw s (by rw [hB]; exact neg_ne_zero.2 h)

lemma isProperAt_fwd_iff {m : ℕ} {B : Mat (m + 1)} (hB : IsSkew B) {w : Fin (m + 1) → Fin (m + 1)}
    (hw : IsChordlessCycle B w) (o : Equiv.Perm (Fin (m + 1))) {s : Fin (m + 1)}
    (h1 : 0 < B (w (s - 1)) (w s)) (h2 : 0 < B (w s) (w (s + 1))) :
    IsProperAt B o (w s) ↔ CycOrd o (w (s - 1)) (w s) (w (s + 1)) := by
  refine ⟨fun h => h _ _ h1 h2, fun h x y hx hy => ?_⟩
  rcases nbr_cases hB hw s hx.ne' with rfl | rfl
  · have := hB (w s) (w (s + 1)); omega
  rcases nbr_cases' hB hw s hy.ne' with rfl | rfl
  · exact h
  · have := hB (w (s - 1)) (w s); omega

lemma isProperAt_bwd_iff {m : ℕ} {B : Mat (m + 1)} (hB : IsSkew B) {w : Fin (m + 1) → Fin (m + 1)}
    (hw : IsChordlessCycle B w) (o : Equiv.Perm (Fin (m + 1))) {s : Fin (m + 1)}
    (h1 : B (w (s - 1)) (w s) < 0) (h2 : B (w s) (w (s + 1)) < 0) :
    IsProperAt B o (w s) ↔ CycOrd o (w (s + 1)) (w s) (w (s - 1)) := by
  have h1' : 0 < B (w (s + 1)) (w s) := by have := hB (w s) (w (s + 1)); omega
  have h2' : 0 < B (w s) (w (s - 1)) := by have := hB (w (s - 1)) (w s); omega
  refine ⟨fun h => h _ _ h1' h2', fun h x y hx hy => ?_⟩
  rcases nbr_cases hB hw s hx.ne' with rfl | rfl
  · rcases nbr_cases' hB hw s hy.ne' with rfl | rfl
    · omega
    · exact h
  · omega

lemma isProperAt_sink {m : ℕ} {B : Mat (m + 1)} (hB : IsSkew B) {w : Fin (m + 1) → Fin (m + 1)}
    (hw : IsChordlessCycle B w) (o : Equiv.Perm (Fin (m + 1))) {s : Fin (m + 1)}
    (h1 : 0 < B (w (s - 1)) (w s)) (h2 : B (w s) (w (s + 1)) < 0) : IsProperAt B o (w s) := by
  intro x y _ hy
  rcases nbr_cases' hB hw s hy.ne' with rfl | rfl
  · omega
  · have := hB (w (s - 1)) (w s); omega

lemma isProperAt_source {m : ℕ} {B : Mat (m + 1)} (hB : IsSkew B) {w : Fin (m + 1) → Fin (m + 1)}
    (hw : IsChordlessCycle B w) (o : Equiv.Perm (Fin (m + 1))) {s : Fin (m + 1)}
    (h1 : B (w (s - 1)) (w s) < 0) (h2 : 0 < B (w s) (w (s + 1))) : IsProperAt B o (w s) := by
  intro x y hx _
  rcases nbr_cases hB hw s hx.ne' with rfl | rfl
  · have := hB (w s) (w (s + 1)); omega
  · omega

lemma cycOrd_famO_iff {m : ℕ} {w : Fin (m + 1) → Fin (m + 1)} (hinj : Function.Injective w) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ m + 1) (s a b c : Fin (m + 1)) :
    CycOrd (famO w hinj k hk1 hk2 s) (w a) (w b) (w c) ↔
      (famKey k (a - s) < famKey k (b - s) ∧ famKey k (b - s) < famKey k (c - s)) ∨
      (famKey k (b - s) < famKey k (c - s) ∧ famKey k (c - s) < famKey k (a - s)) ∨
      (famKey k (c - s) < famKey k (a - s) ∧ famKey k (a - s) < famKey k (b - s)) := by
  unfold CycOrd; simp only [famO_lt_iff]

/-- Three consecutive cyclic positions in decreasing order make a left turn. -/
lemma not_cycOrd_dec {m : ℕ} (hm : 2 ≤ m) (o : Equiv.Perm (Fin (m + 1))) {x y z q : Fin (m + 1)}
    (hx : o.symm x = q + 1 + 1) (hy : o.symm y = q + 1) (hz : o.symm z = q) : ¬ CycOrd o x y z := by
  unfold CycOrd opos
  rw [hx, hy, hz]
  have hq := q.isLt
  have hq1 := (q + 1).isLt
  have hq2 := (q + 1 + 1).isLt
  have hb := Fin.val_add_one q
  have ha := Fin.val_add_one (q + 1)
  by_cases h1 : q = Fin.last m
  · have : q.val = m := by rw [h1, Fin.val_last]
    rw [if_pos h1] at hb
    have h2 : q + 1 ≠ Fin.last m := fun e => by
      have := congrArg Fin.val e; rw [Fin.val_last] at this; omega
    rw [if_neg h2] at ha
    omega
  · rw [if_neg h1] at hb
    by_cases h2 : q + 1 = Fin.last m
    · have : (q + 1).val = m := by rw [h2, Fin.val_last]
      rw [if_pos h2] at ha; omega
    · rw [if_neg h2] at ha
      have : (q + 1).val ≠ m := fun e => h2 (Fin.ext (by simpa using e))
      omega

/-- **[FN, Prop 5.6], corrected.** Let `Q` be a quiver whose underlying graph is the chordless `n`-cycle
`v_0 - v_1 - ⋯ - v_{n-1} - v_0` (`v_i = w i`), with `r`, `ℓ` as in [FN, Prop 3.1], and let `σ` be a
cyclic ordering (any compatible linear order `o`). Then:
* if `wind(Q, σ) < r - 1`, every vertex `v_i` with `v_{i-1} → v_i` is proper in the wiggle class;
* if `wind(Q, σ) > 1 - ℓ`, every vertex `v_i` with `v_{i-1} ← v_i` is proper in the wiggle class;
* if `wind(Q, σ) = r - 1`, every vertex `v_i` with `v_{i-1} → v_i → v_{i+1}` is not proper in the
  wiggle class;
* if `wind(Q, σ) = 1 - ℓ`, every vertex `v_i` with `v_{i-1} ← v_i ← v_{i+1}` is not proper in the
  wiggle class.
(The printed statement has the arrows reversed in all four clauses; see
`fn_prop_5_6_as_printed_false`.) Here `i - 1 = (finRotate n).symm i` and `i + 1 = finRotate n i`. -/
theorem fn_prop_5_6 {B : Mat n} (hB : IsSkew B) {w : Fin n → Fin n} (hw : IsChordlessCycle B w)
    (o : Equiv.Perm (Fin n)) :
    (wind B o w < (rCount B w : ℤ) - 1 →
      ∀ i, 0 < B (w ((finRotate n).symm i)) (w i) → ProperInClass B o (w i)) ∧
    (1 - (lCount B w : ℤ) < wind B o w →
      ∀ i, B (w ((finRotate n).symm i)) (w i) < 0 → ProperInClass B o (w i)) ∧
    (wind B o w = (rCount B w : ℤ) - 1 →
      ∀ i, 0 < B (w ((finRotate n).symm i)) (w i) → 0 < B (w i) (w (finRotate n i)) →
        ¬ ProperInClass B o (w i)) ∧
    (wind B o w = 1 - (lCount B w : ℤ) →
      ∀ i, B (w ((finRotate n).symm i)) (w i) < 0 → B (w i) (w (finRotate n i)) < 0 →
        ¬ ProperInClass B o (w i)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hw.three; omega⟩
  have hm : 2 ≤ m := by have := hw.three; omega
  have hrl := rCount_add_lCount hw
  have hd1 := one_le_descCount hw o
  have hd2 := descCount_le hw o
  have hwd := wind_eq_desc hw o
  simp only [finRotate_symm_apply', finRotate_apply]
  have hneg1 : ((-1 : Fin (m + 1))).val = m := Fin.coe_neg_one
  have hone : ((1 : Fin (m + 1))).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have htwo : ((1 + 1 : Fin (m + 1))).val = 2 := by
    rw [Fin.val_add, hone, Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun hlt i hi => ?_, fun hlt i hi => ?_, fun heq i hi hi' => ?_, fun heq i hi hi' => ?_⟩
  · -- `wind < r - 1`, `v_{i-1} → v_i`
    rcases lt_or_gt_of_ne (hw.adj i) with hneg | hpos
    · rw [finRotate_apply] at hneg
      exact ⟨o, WEquiv.refl B o, isProperAt_sink hB hw o hi hneg⟩
    · rw [finRotate_apply] at hpos
      have hkm : descCount o w + 2 ≤ m + 1 := by omega
      refine ⟨famO w hw.inj _ hd1 hd2 i, wEquiv_of_wind_eq hB hw ?_, ?_⟩
      · rw [wind_eq_desc hw, wind_eq_desc hw, descCount_famO]
      · rw [isProperAt_fwd_iff hB hw _ hi hpos, cycOrd_famO_iff]
        rw [show i - 1 - i = -1 by abel, sub_self, show i + 1 - i = 1 by abel]
        have k1 : famKey (descCount o w) (-1 : Fin (m + 1)) = m - 1 := by
          simp only [famKey, hneg1]; split_ifs <;> first | omega | contradiction
        have k0 : famKey (descCount o w) (0 : Fin (m + 1)) = m := by
          simp only [famKey, Fin.val_zero]; simp
        have k1' : famKey (descCount o w) (1 : Fin (m + 1)) = descCount o w - 1 := by
          simp only [famKey, hone]; split_ifs <;> first | omega | contradiction
        rw [k1, k0, k1']; omega
  · -- `wind > 1 - ℓ`, `v_{i-1} ← v_i`
    rcases lt_or_gt_of_ne (hw.adj i) with hneg | hpos
    · rw [finRotate_apply] at hneg
      have hk2 : 2 ≤ descCount o w := by omega
      refine ⟨famO w hw.inj _ hd1 hd2 (i - 1), wEquiv_of_wind_eq hB hw ?_, ?_⟩
      · rw [wind_eq_desc hw, wind_eq_desc hw, descCount_famO]
      · rw [isProperAt_bwd_iff hB hw _ hi hneg, cycOrd_famO_iff]
        rw [show i + 1 - (i - 1) = 1 + 1 by abel, show i - (i - 1) = 1 by abel, sub_self]
        have k2 : famKey (descCount o w) (1 + 1 : Fin (m + 1)) = descCount o w - 2 := by
          simp only [famKey, htwo]; split_ifs <;> first | omega | contradiction
        have k0 : famKey (descCount o w) (0 : Fin (m + 1)) = m := by
          simp only [famKey, Fin.val_zero]; simp
        have k1' : famKey (descCount o w) (1 : Fin (m + 1)) = descCount o w - 1 := by
          simp only [famKey, hone]; split_ifs <;> first | omega | contradiction
        rw [k2, k0, k1']; omega
    · rw [finRotate_apply] at hpos
      exact ⟨o, WEquiv.refl B o, isProperAt_source hB hw o hi hpos⟩
  · -- `wind = r - 1`: the class is that of `σ_←`
    rintro ⟨o', ho', hp⟩
    have hw' : wind B o' w = (rCount B w : ℤ) - 1 := by
      rw [← wind_eq_of_wEquiv hB ho' w hw.isCycle]; exact heq
    obtain ⟨c, hc⟩ := (wind_eq_r_sub_iff hw o').1 hw'
    have hpos : ∀ j, o'.symm (w j) = c - j := fun j => by
      rw [Equiv.symm_apply_eq, hc, sub_sub_cancel]
    rw [isProperAt_fwd_iff hB hw _ hi hi'] at hp
    exact not_cycOrd_dec hm o' (q := c - (i + 1)) (by rw [hpos]; abel) (by rw [hpos]; abel)
      (hpos _) hp
  · -- `wind = 1 - ℓ`: the class is that of `σ_→`
    rintro ⟨o', ho', hp⟩
    have hw' : wind B o' w = 1 - (lCount B w : ℤ) := by
      rw [← wind_eq_of_wEquiv hB ho' w hw.isCycle]; exact heq
    obtain ⟨c, hc⟩ := (wind_eq_one_sub_iff hw o').1 hw'
    have hpos : ∀ j, o'.symm (w j) = j - c := fun j => by
      rw [Equiv.symm_apply_eq, hc, sub_add_cancel]
    rw [isProperAt_bwd_iff hB hw _ hi hi'] at hp
    exact not_cycOrd_dec hm o' (q := i - 1 - c) (by rw [hpos]; abel) (by rw [hpos]; abel)
      (hpos _) hp

/-! ### [FN, Prop 5.6] as printed is false -/

/-- First claim of [FN, Prop 5.6] as printed: if `wind < r - 1`, every `v_i` with `v_{i-1} ← v_i` is
proper in the wiggle class. -/
def FNProp56Printed1 : Prop :=
  ∀ (n : ℕ) (B : Mat n) (w : Fin n → Fin n) (o : Equiv.Perm (Fin n)), IsSkew B → IsChordlessCycle B w →
    wind B o w < (rCount B w : ℤ) - 1 →
      ∀ i, B (w ((finRotate n).symm i)) (w i) < 0 → ProperInClass B o (w i)

/-- Second claim as printed: if `wind > 1 - ℓ`, every `v_i` with `v_{i-1} → v_i` is proper in the
wiggle class. -/
def FNProp56Printed2 : Prop :=
  ∀ (n : ℕ) (B : Mat n) (w : Fin n → Fin n) (o : Equiv.Perm (Fin n)), IsSkew B → IsChordlessCycle B w →
    1 - (lCount B w : ℤ) < wind B o w →
      ∀ i, 0 < B (w ((finRotate n).symm i)) (w i) → ProperInClass B o (w i)

/-- Third claim as printed: if `wind = r - 1`, every `v_i` with `v_{i-1} ← v_i ← v_{i+1}` is not proper
in the wiggle class. -/
def FNProp56Printed3 : Prop :=
  ∀ (n : ℕ) (B : Mat n) (w : Fin n → Fin n) (o : Equiv.Perm (Fin n)), IsSkew B → IsChordlessCycle B w →
    wind B o w = (rCount B w : ℤ) - 1 →
      ∀ i, B (w ((finRotate n).symm i)) (w i) < 0 → B (w i) (w (finRotate n i)) < 0 →
        ¬ ProperInClass B o (w i)

/-- Fourth claim as printed: if `wind = 1 - ℓ`, every `v_i` with `v_{i-1} → v_i → v_{i+1}` is not
proper in the wiggle class. -/
def FNProp56Printed4 : Prop :=
  ∀ (n : ℕ) (B : Mat n) (w : Fin n → Fin n) (o : Equiv.Perm (Fin n)), IsSkew B → IsChordlessCycle B w →
    wind B o w = 1 - (lCount B w : ℤ) →
      ∀ i, 0 < B (w ((finRotate n).symm i)) (w i) → 0 < B (w i) (w (finRotate n i)) →
        ¬ ProperInClass B o (w i)

/-- The oriented `3`-cycle `0 → 1 → 2 → 0`. -/
def B3 : Mat 3 := !![0, 1, -1; -1, 0, 1; 1, -1, 0]

/-- Traversal `0 → 1 → 2 → 0` (all arrows forward). -/
def w3f : Fin 3 → Fin 3 := ![0, 1, 2]

/-- Traversal `0 - 2 - 1 - 0` (all arrows backward). -/
def w3b : Fin 3 → Fin 3 := ![0, 2, 1]

lemma B3_skew : IsSkew B3 := by unfold IsSkew B3; decide

lemma w3f_cycle : IsChordlessCycle B3 w3f where
  three := le_refl 3
  inj := by unfold w3f; decide
  adj := by simp only [finRotate_apply]; unfold B3 w3f; decide
  chordless := by simp only [finRotate_apply]; unfold B3 w3f; decide

lemma w3b_cycle : IsChordlessCycle B3 w3b where
  three := le_refl 3
  inj := by unfold w3b; decide
  adj := by simp only [finRotate_apply]; unfold B3 w3b; decide
  chordless := by simp only [finRotate_apply]; unfold B3 w3b; decide

lemma rl_w3f : rCount B3 w3f = 3 ∧ lCount B3 w3f = 0 := by
  unfold rCount lCount; simp only [finRotate_apply]; unfold B3 w3f; decide

lemma rl_w3b : rCount B3 w3b = 0 ∧ lCount B3 w3b = 3 := by
  unfold rCount lCount; simp only [finRotate_apply]; unfold B3 w3b; decide

/-- **[FN, Prop 5.6] as printed is false**: each of its four claims fails for the oriented `3`-cycle
`0 → 1 → 2 → 0` (traversed forwards or backwards, with a suitable cyclic ordering). For instance, in
the cyclic ordering `(0, 1, 2)` the winding number is `1 = 1 - ℓ` and every vertex lies in the middle
of a path `v_{i-1} → v_i → v_{i+1}`, yet every vertex is proper ([FN, Ex 6.3]); the printed fourth
claim says that none is. The corrected statement is `fn_prop_5_6`. -/
theorem fn_prop_5_6_as_printed_false :
    ¬ FNProp56Printed1 ∧ ¬ FNProp56Printed2 ∧ ¬ FNProp56Printed3 ∧ ¬ FNProp56Printed4 := by
  have hsw : ∀ a : Fin 3, (Equiv.swap (1 : Fin 3) 2) a = w3b (a + 0) := by decide
  have hsw' : ∀ a : Fin 3, (Equiv.swap (1 : Fin 3) 2) a = w3f (0 - a) := by decide
  have hid : ∀ a : Fin 3, (1 : Equiv.Perm (Fin 3)) a = w3b (0 - a) := by decide
  have hid' : ∀ a : Fin 3, (1 : Equiv.Perm (Fin 3)) a = w3f (a + 0) := by decide
  have e1 : (finRotate 3).symm 1 = 0 := by rw [finRotate_symm_apply']; decide
  have e2 : finRotate 3 1 = 2 := by rw [finRotate_apply]; decide
  obtain ⟨rf, lf⟩ := rl_w3f
  obtain ⟨rb, lb⟩ := rl_w3b
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · -- clause 1 fails: `w3b`, ordering `σ_→`, vertex `v_1 = 2`
    have hw := (wind_eq_one_sub_iff w3b_cycle (Equiv.swap 1 2)).2 ⟨0, hsw⟩
    have hp := h 3 B3 w3b (Equiv.swap 1 2) B3_skew w3b_cycle (by rw [hw, rb, lb]; norm_num) 1
      (by rw [e1]; unfold B3 w3b; decide)
    exact (fn_prop_5_6 B3_skew w3b_cycle (Equiv.swap 1 2)).2.2.2 hw 1
      (by rw [e1]; unfold B3 w3b; decide) (by rw [e2]; unfold B3 w3b; decide) hp
  · -- clause 2 fails: `w3f`, ordering `σ_←`, vertex `v_1 = 1`
    have hw := (wind_eq_r_sub_iff w3f_cycle (Equiv.swap 1 2)).2 ⟨0, hsw'⟩
    have hp := h 3 B3 w3f (Equiv.swap 1 2) B3_skew w3f_cycle (by rw [hw, rf, lf]; norm_num) 1
      (by rw [e1]; unfold B3 w3f; decide)
    exact (fn_prop_5_6 B3_skew w3f_cycle (Equiv.swap 1 2)).2.2.1 hw 1
      (by rw [e1]; unfold B3 w3f; decide) (by rw [e2]; unfold B3 w3f; decide) hp
  · -- clause 3 fails: `w3b`, ordering `σ_← = (0, 1, 2)`, vertex `v_1 = 2` is proper
    have hw := (wind_eq_r_sub_iff w3b_cycle 1).2 ⟨0, hid⟩
    refine h 3 B3 w3b 1 B3_skew w3b_cycle hw 1 (by rw [e1]; unfold B3 w3b; decide)
      (by rw [e2]; unfold B3 w3b; decide) ⟨1, WEquiv.refl B3 1, ?_⟩
    unfold IsProperAt CycOrd opos B3 w3b; decide
  · -- clause 4 fails: `w3f`, ordering `σ_→ = (0, 1, 2)`, vertex `v_1 = 1` is proper
    have hw := (wind_eq_one_sub_iff w3f_cycle 1).2 ⟨0, hid'⟩
    refine h 3 B3 w3f 1 B3_skew w3f_cycle hw 1 (by rw [e1]; unfold B3 w3f; decide)
      (by rw [e2]; unfold B3 w3f; decide) ⟨1, WEquiv.refl B3 1, ?_⟩
    unfold IsProperAt CycOrd opos B3 w3f; decide

end QuiverMutation.COQ2
