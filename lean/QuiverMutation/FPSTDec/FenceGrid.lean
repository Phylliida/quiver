import QuiverMutation.FPSTDec.RuleSeq
import QuiverMutation.FPSTConj.Lissajous

/-!
# The fence quiver `F_{a,b}` is the forward rule quiver

Notes: `docs/formalization-survey/agents/FPDEC.md` (FPDEC2, step 4); astraprover's proof
(`docs/prover-prompts-2026-12-08/P1-PROOF.md` §2, first paragraph).

The word `(P₀P₁)^a = alt b 0 (2a)` has the letter of level `lev m (x % m)` at position `x < a m` (`m = b - 1`,
`lev m r = 2r + 2` for `r < m / 2`, `2(r - m/2) + 1` otherwise). Its faces are the positions `i m + r` with
`1 ≤ i < a`, `r < m`, and the face `(i, r)` is the box vertex `(i, lev m r)`.

* **`fence_eq_rq`**: `FQ (σL (alt b 0 (2a))) = (RQ (a - 1) (b - 1) (fun _ => 1)).submatrix e e`.
-/

namespace QuiverMutation.FPSTDec

open QuiverMutation FPSTConj

/-- Level of the `r`-th letter of `P₀ P₁` (`m = b - 1` levels). -/
def lev (m r : ℕ) : ℕ := if r < m / 2 then 2 * r + 2 else 2 * (r - m / 2) + 1

lemma P_succ (q b : ℕ) (hb : 1 ≤ b) : P q (b + 1) = P q b ++ (if b % 2 = q % 2 then [b] else []) := by
  unfold P
  rw [show b + 1 - 1 = (b - 1) + 1 by omega, List.range_succ, List.map_append, List.filter_append]
  congr 1
  simp only [List.map_cons, List.map_nil, show b - 1 + 1 = b by omega]
  by_cases h : b % 2 = q % 2 <;> simp [h]

lemma P0_eq : ∀ b, P 0 b = (List.range ((b - 1) / 2)).map (fun r => 2 * r + 2)
  | 0 => by simp [P]
  | b + 1 => by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [P]
    · rw [P_succ 0 b hb, P0_eq b]
      rcases Nat.mod_two_eq_zero_or_one b with h | h
      · rw [if_pos (by omega), show (b + 1 - 1) / 2 = (b - 1) / 2 + 1 by omega, List.range_succ, List.map_append]
        simp; omega
      · rw [if_neg (by omega), show (b + 1 - 1) / 2 = (b - 1) / 2 by omega, List.append_nil]

lemma P1_eq : ∀ b, P 1 b = (List.range (b / 2)).map (fun r => 2 * r + 1)
  | 0 => by simp [P]
  | b + 1 => by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [P]
    · rw [P_succ 1 b hb, P1_eq b]
      rcases Nat.mod_two_eq_zero_or_one b with h | h
      · rw [if_neg (by omega), show (b + 1) / 2 = b / 2 by omega, List.append_nil]
      · rw [if_pos (by omega), show (b + 1) / 2 = b / 2 + 1 by omega, List.range_succ, List.map_append]
        simp; omega

lemma blk_length (b : ℕ) : (P 0 b ++ P 1 b).length = b - 1 := by
  rw [P0_eq, P1_eq]; simp; omega

lemma blk_getD (b r : ℕ) (hr : r < b - 1) : (P 0 b ++ P 1 b).getD r 0 = lev (b - 1) r := by
  rw [P0_eq, P1_eq]
  unfold lev
  by_cases h : r < (b - 1) / 2
  · rw [if_pos h]
    have hl : r < ((List.range ((b - 1) / 2)).map (fun r => 2 * r + 2)).length := by simp; exact h
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hl, h]
  · rw [if_neg h]
    have hl : ((List.range ((b - 1) / 2)).map (fun r => 2 * r + 2)).length ≤ r := by simp; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hl]
    rw [List.getElem?_range (by omega)]; simp

lemma alt_two (b : ℕ) : ∀ a, alt b (2 * a) 2 = P 0 b ++ P 1 b
  | 0 => by simp [alt, List.range_succ]
  | a + 1 => by rw [show 2 * (a + 1) = 2 * a + 2 by ring, alt_shift2, alt_two b a]

lemma alt_succ2 (b a : ℕ) : alt b 0 (2 * (a + 1)) = alt b 0 (2 * a) ++ (P 0 b ++ P 1 b) := by
  rw [show 2 * (a + 1) = 2 * a + 2 by ring, alt_add, zero_add, alt_two]

lemma alt_length (b : ℕ) : ∀ a, (alt b 0 (2 * a)).length = a * (b - 1)
  | 0 => by simp [alt]
  | a + 1 => by rw [alt_succ2, List.length_append, alt_length b a, blk_length]; ring

lemma alt_getD (b : ℕ) : ∀ a x, x < a * (b - 1) → (alt b 0 (2 * a)).getD x 0 = lev (b - 1) (x % (b - 1))
  | 0, x, h => by simp at h
  | a + 1, x, h => by
    rw [alt_succ2]
    by_cases hx : x < a * (b - 1)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [alt_length]; exact hx),
        ← List.getD_eq_getElem?_getD, alt_getD b a x hx]
    · have h' : x < a * (b - 1) + (b - 1) := by rw [Nat.add_mul, one_mul] at h; exact h
      have hl : (alt b 0 (2 * a)).length ≤ x := by rw [alt_length]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hl, ← List.getD_eq_getElem?_getD,
        alt_length, blk_getD b _ (by omega)]
      congr 1
      have h1 : x = (x - a * (b - 1)) + a * (b - 1) := by omega
      conv_rhs => rw [h1]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- The fence word of `F_{a,b}`. -/
abbrev fw (a b : ℕ) : List Ltr := σL (alt b 0 (2 * a))

lemma fw_length (a b : ℕ) : (fw a b).length = a * (b - 1) := by simp [fw, σL, alt_length]

lemma toW_fw (a b x : ℕ) (hx : x < a * (b - 1)) : toW (fw a b) x = ⟨true, lev (b - 1) (x % (b - 1))⟩ := by
  unfold toW
  have : (σL (alt b 0 (2 * a))).getD x ⟨true, 0⟩ = ⟨true, (alt b 0 (2 * a)).getD x 0⟩ := by
    simp [σL, List.getD_eq_getElem?_getD]
  rw [this, alt_getD b a x hx]

/-! ### Positions, faces and predecessors -/

lemma lev_inj {m r r' : ℕ} (hr : r < m) (hr' : r' < m) (h : lev m r = lev m r') : r = r' := by
  unfold lev at h; split_ifs at h <;> omega

lemma lev_pos (m r : ℕ) : 1 ≤ lev m r := by unfold lev; split_ifs <;> omega

lemma lev_le {m r : ℕ} (hr : r < m) : lev m r ≤ m := by unfold lev; split_ifs <;> omega

lemma pos_lt {m r r' : ℕ} (hr : r < m) (hr' : r' < m) (i i' : ℕ) :
    i * m + r < i' * m + r' ↔ i < i' ∨ (i = i' ∧ r < r') := by
  constructor
  · intro h
    rcases lt_trichotomy i i' with hi | rfl | hi
    · left; exact hi
    · right; exact ⟨rfl, by omega⟩
    · exfalso
      have : (i' + 1) * m ≤ i * m := Nat.mul_le_mul_right m hi
      nlinarith
  · rintro (hi | ⟨rfl, hr⟩)
    · have : (i + 1) * m ≤ i' * m := Nat.mul_le_mul_right m hi
      nlinarith
    · omega

lemma pos_le {m r r' : ℕ} (hr : r < m) (hr' : r' < m) (i i' : ℕ) :
    i * m + r ≤ i' * m + r' ↔ i < i' ∨ (i = i' ∧ r ≤ r') := by
  rw [← not_lt, pos_lt hr' hr]; omega

lemma pos_eq {m r r' : ℕ} (hr : r < m) (hr' : r' < m) (i i' : ℕ) :
    i * m + r = i' * m + r' ↔ i = i' ∧ r = r' := by
  rw [le_antisymm_iff, pos_le hr hr', pos_le hr' hr]; omega

lemma pos_bound {m r a i : ℕ} (hr : r < m) (hi : i < a) : i * m + r < a * m := by
  have : (i + 1) * m ≤ a * m := Nat.mul_le_mul_right m hi
  nlinarith

lemma pos_mod {m r : ℕ} (hr : r < m) (i : ℕ) : (i * m + r) % m = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

lemma pos_div {m r : ℕ} (hr : r < m) (i : ℕ) : (i * m + r) / m = i := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]

section word

variable (a b : ℕ)

lemma W_pos {i r : ℕ} (hi : i < a) (hr : r < b - 1) :
    toW (fw a b) (i * (b - 1) + r) = ⟨true, lev (b - 1) r⟩ := by
  rw [toW_fw a b _ (pos_bound hr hi), pos_mod hr]

lemma prv_pos {j r : ℕ} (hj : j + 1 < a) (hr : r < b - 1) :
    prv (wev (toW (fw a b))) ((j + 1) * (b - 1) + r) = j * (b - 1) + r := by
  apply prv_eq_of
  · rw [pos_lt hr hr]; omega
  · simp only [wev, Ltr.toEv, W_pos a b (by omega : j < a) hr, W_pos a b hj hr]
  · intro x hx1 hx2
    have hxN : x < a * (b - 1) := lt_trans hx2 (pos_bound hr hj)
    simp only [wev, Ltr.toEv, toW_fw a b x hxN, W_pos a b hj hr]
    intro hl
    have hrx := lev_inj (Nat.mod_lt x (by omega)) hr hl
    have hx : x = x / (b - 1) * (b - 1) + r := by rw [← hrx, Nat.div_add_mod']
    rw [hx, pos_lt hr hr] at hx1 hx2
    omega

lemma hasPrev_pos {j r : ℕ} (hj : j + 1 < a) (hr : r < b - 1) :
    HasPrev (wev (toW (fw a b))) ((j + 1) * (b - 1) + r) :=
  hasPrev_of (p := j * (b - 1) + r) (by rw [pos_lt hr hr]; omega)
    (by simp only [wev, Ltr.toEv, W_pos a b (by omega : j < a) hr, W_pos a b hj hr])

lemma face_ge {x : ℕ} (hx : x < a * (b - 1)) (h : HasPrev (wev (toW (fw a b))) x) : b - 1 ≤ x := by
  by_contra hlt
  obtain ⟨y, hy, hl⟩ := h
  simp only [wev, Ltr.toEv, toW_fw a b x hx, toW_fw a b y (by omega)] at hl
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hl
  have := lev_inj (by omega) (by omega) hl
  omega

lemma hor_val {w : ℕ → Ltr} {s u v lu lv : ℕ} (hu : w u = ⟨true, lu⟩) (hv : w v = ⟨true, lv⟩) :
    hor w s u v = if lu + 1 = s ∧ ¬ lv + 1 = s then 1 else if ¬ lu + 1 = s ∧ lv + 1 = s then -1 else 0 := by
  simp [hor, White, hu, hv]

lemma adjT_core {j j' r r' : ℕ} (hj : j + 1 < a) (hj' : j' + 1 < a) (hr : r < b - 1) (hr' : r' < b - 1) :
    adjT (toW (fw a b)) ((j + 1) * (b - 1) + r) ((j' + 1) * (b - 1) + r') =
      if lev (b - 1) r' = lev (b - 1) r + 1 then
        (if r < r' then (if j' = j then -1 else if j' + 1 = j then 1 else 0)
         else (if j' = j then 1 else if j' = j + 1 then -1 else 0)) else 0 := by
  have e1 := W_pos a b hj hr
  have e2 := W_pos a b hj' hr'
  have e3 := W_pos a b (by omega : j < a) hr
  have e4 := W_pos a b (by omega : j' < a) hr'
  unfold adjT
  rw [prv_pos a b hj hr, prv_pos a b hj' hr', e1, e2]
  simp only
  by_cases hl : lev (b - 1) r' = lev (b - 1) r + 1
  swap
  · rw [if_neg (fun h => hl h.1), if_neg hl]
  rw [if_pos hl]
  simp only [hl, true_and]
  have hrr : r ≠ r' := fun h => by subst h; omega
  have hlt := pos_lt hr hr'; have hlt' := pos_lt hr' hr
  have hle := pos_le hr hr'; have hle' := pos_le hr' hr
  rcases lt_or_gt_of_ne hrr with h | h
  · rw [if_pos h]
    by_cases h1 : j' = j
    · subst h1
      rw [if_pos rfl, max_eq_right ((hle _ _).mpr (by omega)), min_eq_left ((hle _ _).mpr (by omega)),
        if_pos ((hlt' _ _).mpr (by omega)), hor_val e4 e1]
      simp only [hl]; split_ifs <;> (try simp only [false_and, and_false, and_true, true_and, not_false_eq_true, not_true_eq_false, false_or, or_false, true_or, or_true] at *) <;> omega
    by_cases h2 : j' + 1 = j
    · subst h2
      rw [if_neg h1, if_pos rfl, max_eq_left ((hle' _ _).mpr (by omega)),
        min_eq_right ((hle' _ _).mpr (by omega)), if_pos ((hlt _ _).mpr (by omega)), hor_val e3 e2]
      simp only [hl]; split_ifs <;> (try simp only [false_and, and_false, and_true, true_and, not_false_eq_true, not_true_eq_false, false_or, or_false, true_or, or_true] at *) <;> omega
    · rw [if_neg h1, if_neg h2, if_neg]
      intro hc
      have c1 := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hc (min_le_right _ _))
      have c2 := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hc (min_le_left _ _))
      rw [hlt] at c1; rw [hlt'] at c2
      omega
  · rw [if_neg (show ¬ r < r' by omega)]
    by_cases h1 : j' = j
    · subst h1
      rw [if_pos rfl, max_eq_left ((hle' _ _).mpr (by omega)), min_eq_right ((hle' _ _).mpr (by omega)),
        if_pos ((hlt _ _).mpr (by omega)), hor_val e3 e2]
      simp only [hl]; split_ifs <;> (try simp only [false_and, and_false, and_true, true_and, not_false_eq_true, not_true_eq_false, false_or, or_false, true_or, or_true] at *) <;> omega
    by_cases h2 : j' = j + 1
    · subst h2
      rw [if_neg h1, if_pos rfl, max_eq_right ((hle _ _).mpr (by omega)),
        min_eq_left ((hle _ _).mpr (by omega)), if_pos ((hlt' _ _).mpr (by omega)), hor_val e4 e1]
      simp only [hl]; split_ifs <;> (try simp only [false_and, and_false, and_true, true_and, not_false_eq_true, not_true_eq_false, false_or, or_false, true_or, or_true] at *) <;> omega
    · rw [if_neg h1, if_neg h2, if_neg]
      intro hc
      have c1 := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hc (min_le_right _ _))
      have c2 := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hc (min_le_left _ _))
      rw [hlt] at c1; rw [hlt'] at c2
      omega


lemma lev_adj {m r r' : ℕ} (hr : r < m) (hr' : r' < m) (h : lev m r' = lev m r + 1) :
    r < r' ↔ lev m r % 2 = 0 := by
  unfold lev at h ⊢; split_ifs at h ⊢ <;> omega

set_option maxHeartbeats 4000000 in
lemma fq_arith (j j' l l' : ℕ) (hl : l' = l + 1) :
    (if l % 2 = 0 then (if j' = j then (-1 : ℤ) else if j' + 1 = j then 1 else 0)
      else (if j' = j then 1 else if j' = j + 1 then -1 else 0)) =
    rq (fun _ => 1) (j + 1, l) (j' + 1, l') := by
  subst hl
  unfold rq hv vv dd; simp only
  split_ifs <;> (try simp only [false_and, and_false, and_true, true_and, not_false_eq_true, not_true_eq_false, false_or, or_false, true_or, or_true] at *) <;> omega

set_option maxHeartbeats 4000000 in
lemma fq_core {j j' r r' : ℕ} (hj : j + 1 < a) (hj' : j' + 1 < a) (hr : r < b - 1) (hr' : r' < b - 1) :
    fq (toW (fw a b)) ((j + 1) * (b - 1) + r) ((j' + 1) * (b - 1) + r') =
      rq (fun _ => 1) (j + 1, lev (b - 1) r) (j' + 1, lev (b - 1) r') := by
  have e1 := W_pos a b hj hr
  have e2 := W_pos a b hj' hr'
  unfold fq
  rw [adjT_core a b hj hj' hr hr', adjT_core a b hj' hj hr' hr, prv_pos a b hj hr, prv_pos a b hj' hr']
  simp only [sgnL, e1, e2, pos_eq hr' hr, pos_eq hr hr', if_true]
  by_cases hrr : r = r'
  · subst hrr
    rw [rq_row' (fun _ => 1) (u := (j + 1, lev (b - 1) r)) (v := (j' + 1, lev (b - 1) r)) rfl]
    unfold hv
    simp only [lt_irrefl, if_false, show ¬(lev (b - 1) r = lev (b - 1) r + 1) by omega]
    split_ifs <;> (try simp only [false_and, and_false, and_true, true_and, not_false_eq_true, not_true_eq_false, false_or, or_false, true_or, or_true] at *) <;> omega
  · have hl : lev (b - 1) r ≠ lev (b - 1) r' := fun h => hrr (lev_inj hr hr' h)
    have hl' : lev (b - 1) r' ≠ lev (b - 1) r := fun h => hl h.symm
    simp only [hl, hl', false_and, if_false, Ne.symm hrr, hrr, and_false, sub_zero, zero_sub]
    by_cases h1 : lev (b - 1) r' = lev (b - 1) r + 1
    · rw [if_pos h1, if_neg (show ¬ lev (b - 1) r = lev (b - 1) r' + 1 by omega)]
      simp only [lev_adj hr hr' h1, sub_zero, zero_add]
      exact fq_arith j j' _ _ h1
    by_cases h2 : lev (b - 1) r = lev (b - 1) r' + 1
    · rw [if_neg h1, if_pos h2]
      simp only [lev_adj hr' hr h2, zero_add]
      rw [rq_skew, ← fq_arith j' j _ _ h2]
      split_ifs <;> (try simp only [false_and, and_false, and_true, true_and, not_false_eq_true, not_true_eq_false, false_or, or_false, true_or, or_true] at *) <;> omega
    · rw [if_neg h1, if_neg h2]
      unfold rq dd hv vv
      simp only [hl, if_false]
      split_ifs <;> (try simp only [false_and, and_false, and_true, true_and, not_false_eq_true, not_true_eq_false, false_or, or_false, true_or, or_true] at *) <;> omega

/-- Inverse of `lev`. -/
def idx (m l : ℕ) : ℕ := if l % 2 = 0 then l / 2 - 1 else m / 2 + (l - 1) / 2

lemma lev_idx {m l : ℕ} (hl1 : 1 ≤ l) (hlm : l ≤ m) : lev m (idx m l) = l := by
  unfold lev idx; split_ifs <;> omega

lemma idx_lt {m l : ℕ} (hl1 : 1 ≤ l) (hlm : l ≤ m) : idx m l < m := by
  unfold idx; split_ifs <;> omega

lemma idx_lev {m r : ℕ} (hr : r < m) : idx m (lev m r) = r := by
  unfold lev idx; split_ifs <;> omega

/-- The faces of `F_{a,b}` are the box vertices. -/
def fe (hb : 2 ≤ b) : Face (toW (fw a b)) (fw a b).length ≃ Fin ((a - 1) * (b - 1)) where
  toFun f := ofBox (a - 1) (b - 1) (f.1.1 / (b - 1), lev (b - 1) (f.1.1 % (b - 1))) (by
    have hfN : f.1.1 < a * (b - 1) := fw_length a b ▸ f.1.2
    have hge := face_ge a b hfN f.2
    have h1 : 0 < f.1.1 / (b - 1) := Nat.div_pos hge (by omega)
    have h2 : f.1.1 / (b - 1) < a := (Nat.div_lt_iff_lt_mul (by omega)).mpr hfN
    exact ⟨h1, by omega, lev_pos _ _, lev_le (Nat.mod_lt _ (by omega))⟩)
  invFun k := ⟨⟨(crd _ _ k).1 * (b - 1) + idx (b - 1) (crd _ _ k).2, by
      have hk := crd_box _ _ k; unfold InBox at hk
      rw [fw_length]
      exact pos_bound (idx_lt hk.2.2.1 hk.2.2.2) (by omega)⟩, by
      have hk := crd_box _ _ k; unfold InBox at hk
      have := hasPrev_pos a b (j := (crd _ _ k).1 - 1) (by omega) (idx_lt hk.2.2.1 hk.2.2.2)
      rwa [Nat.sub_add_cancel hk.1] at this⟩
  left_inv f := by
    apply Subtype.ext; apply Fin.ext
    simp only [crd_ofBox]
    rw [idx_lev (Nat.mod_lt _ (by omega)), Nat.div_add_mod']
  right_inv k := by
    have hk := crd_box _ _ k; unfold InBox at hk
    apply crd_inj
    simp only [crd_ofBox]
    rw [pos_div (idx_lt hk.2.2.1 hk.2.2.2), pos_mod (idx_lt hk.2.2.1 hk.2.2.2), lev_idx hk.2.2.1 hk.2.2.2]

/-- **The fence quiver `F_{a,b}` is the forward rule quiver** (P1-PROOF §2, first paragraph). -/
theorem fence_eq_rq (hb : 2 ≤ b) :
    FQ (fw a b) = (RQ (a - 1) (b - 1) (fun _ => 1)).submatrix (fe a b hb) (fe a b hb) := by
  ext f g
  have hfN : f.1.1 < a * (b - 1) := fw_length a b ▸ f.1.2
  have hgN : g.1.1 < a * (b - 1) := fw_length a b ▸ g.1.2
  have hf1 : 0 < f.1.1 / (b - 1) := Nat.div_pos (face_ge a b hfN f.2) (by omega)
  have hg1 : 0 < g.1.1 / (b - 1) := Nat.div_pos (face_ge a b hgN g.2) (by omega)
  have hf2 : f.1.1 / (b - 1) < a := (Nat.div_lt_iff_lt_mul (by omega)).mpr hfN
  have hg2 : g.1.1 / (b - 1) < a := (Nat.div_lt_iff_lt_mul (by omega)).mpr hgN
  have h := fq_core a b (j := f.1.1 / (b - 1) - 1) (j' := g.1.1 / (b - 1) - 1) (r := f.1.1 % (b - 1))
    (r' := g.1.1 % (b - 1)) (by omega) (by omega) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  rw [Nat.sub_add_cancel hf1, Nat.sub_add_cancel hg1, Nat.div_add_mod', Nat.div_add_mod'] at h
  simp only [FQ, fenceQuiver, Matrix.submatrix_apply, RQ, fe, Equiv.coe_fn_mk, crd_ofBox]
  exact h

/-- **`F_{a,b}` is mutation equivalent to the square grid `B₀`** (P1-PROOF §2). -/
theorem fence_grid (hb : 2 ≤ b) : QEquiv (FQ (fw a b)) (gridBs (a - 1) (b - 1) 0) :=
  (QEquiv.of_eq_submatrix (fe a b hb) (fence_eq_rq a b hb)).trans
    ⟨Equiv.refl _, by simpa using rq_fwd_grid (a - 1) (b - 1)⟩

end word

end QuiverMutation.FPSTDec
