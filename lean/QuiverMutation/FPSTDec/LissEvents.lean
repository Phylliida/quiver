import QuiverMutation.FPSTConj2.Wiring
import Mathlib.Data.List.GetD

/-!
# The event word of the Lissajous divide in column coordinates

Notes: `docs/formalization-survey/fpdec/BLUEPRINT.md` §2.3.

The events of `liss a b c` (FPST Def. 16.1 as a scannable divide, `FPSTConj.liss`) are read column by column:
column `J ∈ [0, a]` contains the levels `l ∈ [1, b-1]` with `l ≡ c + J (mod 2)` in increasing order (column `0`:
left caps, columns `1, …, a-1`: crossings, column `a`: right caps). For a position `x < N`:
* `col x` is its column, and `(col x, lvl x)` is lexicographically increasing in `x` (`lt_iff_lex`);
* `lvl x ≡ c + col x`, `1 ≤ lvl x ≤ b - 1` (`lvl_bounds`); `x` is a node iff `1 ≤ col x ≤ a - 1` (`node_iff`);
* every admissible `(J, l)` occurs (`exists_pos`).
Consequences: `HasPrev x ↔ 2 ≤ col x`, and `prv x` is the event at `(col x - 2, lvl x)`.
-/

namespace QuiverMutation.FPSTDec

open FPSTConj Finset

/-! ### Flattening lists over `range` -/

lemma length_flatMap_range (f : ℕ → List ℕ) (n : ℕ) :
    ((List.range n).flatMap f).length = ∑ i ∈ range n, (f i).length := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, sum_range_succ]; simp

lemma getD_flatMap_range (f : ℕ → List ℕ) : ∀ (n J k : ℕ), J < n → k < (f J).length →
    ((List.range n).flatMap f).getD ((∑ i ∈ range J, (f i).length) + k) 0 = (f J).getD k 0
  | 0, J, k, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, J, k, hJ, hk => by
    rw [List.range_succ, List.flatMap_append]
    by_cases hJn : J < n
    · have hlt : (∑ i ∈ range J, (f i).length) + k < ((List.range n).flatMap f).length := by
        rw [length_flatMap_range]
        have := sum_range_succ (fun i => (f i).length) J
        have h2 : ∑ i ∈ range (J + 1), (f i).length ≤ ∑ i ∈ range n, (f i).length :=
          sum_le_sum_of_subset (range_subset_range.mpr hJn)
        omega
      rw [List.getD_append _ _ _ _ hlt, getD_flatMap_range f n J k hJn hk]
    · have hJ' : J = n := by omega
      subst hJ'
      rw [List.getD_append_right _ _ _ _ (by rw [length_flatMap_range]; omega), length_flatMap_range]
      simp

section liss

variable (a b c : ℕ)

/-- Column `J` of the Lissajous event word. -/
def colL (J : ℕ) : List ℕ := P (c + J) b

/-- The position where column `J` starts. -/
def off (J : ℕ) : ℕ := ∑ i ∈ range J, (colL b c i).length

lemma off_succ (J : ℕ) : off b c (J + 1) = off b c J + (colL b c J).length := by
  simp [off, sum_range_succ]

lemma off_mono {J J' : ℕ} (h : J ≤ J') : off b c J ≤ off b c J' :=
  sum_le_sum_of_subset (range_subset_range.mpr h)

lemma liss_events (ha : 1 ≤ a) :
    (liss a b c).L ++ (liss a b c).w ++ (liss a b c).R = (List.range (a + 1)).flatMap (colL b c) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rw [List.range_succ_eq_map, List.flatMap_cons, List.range_succ, List.map_append, List.flatMap_append,
    List.flatMap_map]
  simp only [liss, colL, Nat.add_sub_cancel, Nat.add_zero, List.map_cons, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Nat.succ_eq_add_one, List.append_assoc]
  simp only [show ∀ j, c + 1 + j = c + (j + 1) from fun j => by omega]

lemma liss_N (ha : 1 ≤ a) : (liss a b c).N = off b c (a + 1) := by
  have h := congrArg List.length (liss_events a b c ha)
  simp only [List.length_append, length_flatMap_range] at h
  rw [ScanDivide.N, h]; rfl

lemma liss_lvl (ha : 1 ≤ a) (x : ℕ) :
    ((liss a b c).ev x).lvl = ((List.range (a + 1)).flatMap (colL b c)).getD x 0 := by
  rw [← liss_events a b c ha]
  set D := liss a b c
  unfold ScanDivide.ev
  split_ifs with h1 h2
  · simp only; rw [List.append_assoc, List.getD_append _ _ _ _ h1]
  · simp only
    rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by omega)]
  · simp only
    rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_append]
    congr 1; omega

lemma liss_L_length : (liss a b c).L.length = off b c 1 := by simp [liss, off, colL]

lemma liss_Lw_length (ha : 1 ≤ a) : (liss a b c).L.length + (liss a b c).w.length = off b c a := by
  have h1 := liss_N a b c ha
  have h2 : (liss a b c).R.length = (colL b c a).length := by simp [liss, colL]
  rw [off_succ, ScanDivide.N, h2] at h1
  omega

/-- The column of position `x`. -/
def col (x : ℕ) : ℕ := Nat.findGreatest (fun J => off b c J ≤ x) a

lemma col_le (x : ℕ) : col a b c x ≤ a := Nat.findGreatest_le a

lemma off_col_le (x : ℕ) : off b c (col a b c x) ≤ x := by
  have h0 : off b c 0 ≤ x := by simp [off]
  exact Nat.findGreatest_spec (P := fun J => off b c J ≤ x) (Nat.zero_le a) h0

lemma lt_off_col_succ {x : ℕ} (hx : x < off b c (a + 1)) : x < off b c (col a b c x + 1) := by
  by_cases hc : col a b c x = a
  · rw [hc]; exact hx
  · by_contra h
    exact Nat.findGreatest_is_greatest (P := fun J => off b c J ≤ x) (k := col a b c x + 1) (n := a)
      (by unfold col; omega)
      (by have := col_le a b c x; omega) (by push_neg at h; exact h)

lemma col_unique {x J : ℕ} (hJ : J ≤ a) (h1 : off b c J ≤ x) (h2 : x < off b c (J + 1)) :
    col a b c x = J := by
  have hx : x < off b c (a + 1) := lt_of_lt_of_le h2 (off_mono b c (by omega))
  have e1 := off_col_le a b c x
  have e2 := lt_off_col_succ a b c hx
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := off_mono b c (show col a b c x + 1 ≤ J by omega); omega
  · have := off_mono b c (show J + 1 ≤ col a b c x by omega); omega

variable {a b c}

lemma lvl_col (ha : 1 ≤ a) {x : ℕ} (hx : x < (liss a b c).N) :
    ((liss a b c).ev x).lvl = (colL b c (col a b c x)).getD (x - off b c (col a b c x)) 0 := by
  rw [liss_N a b c ha] at hx
  rw [liss_lvl a b c ha]
  have h1 := off_col_le a b c x
  have h2 := lt_off_col_succ a b c hx
  rw [off_succ] at h2
  have := getD_flatMap_range (colL b c) (a + 1) (col a b c x) (x - off b c (col a b c x))
    (by have := col_le a b c x; omega) (by omega)
  rw [← this]; congr 1
  show x = off b c (col a b c x) + (x - off b c (col a b c x)); omega

lemma lvl_mem (ha : 1 ≤ a) {x : ℕ} (hx : x < (liss a b c).N) :
    ((liss a b c).ev x).lvl ∈ colL b c (col a b c x) := by
  rw [lvl_col ha hx]
  have h2 := lt_off_col_succ a b c (by rwa [liss_N a b c ha] at hx)
  have h1 := off_col_le a b c x
  rw [off_succ] at h2
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

lemma lvl_bounds (ha : 1 ≤ a) {x : ℕ} (hx : x < (liss a b c).N) :
    1 ≤ ((liss a b c).ev x).lvl ∧ ((liss a b c).ev x).lvl + 1 ≤ b ∧
      ((liss a b c).ev x).lvl % 2 = (c + col a b c x) % 2 :=
  mem_P (lvl_mem ha hx)

lemma node_iff (ha : 1 ≤ a) {x : ℕ} (hx : x < (liss a b c).N) :
    ((liss a b c).ev x).node = true ↔ 1 ≤ col a b c x ∧ col a b c x + 1 ≤ a := by
  rw [ScanDivide.ev_node_iff, liss_Lw_length a b c ha, liss_L_length]
  have h1 := off_col_le a b c x
  have h2 := lt_off_col_succ a b c (by rwa [liss_N a b c ha] at hx)
  have hca := col_le a b c x
  constructor
  · rintro ⟨e1, e2⟩
    constructor
    · by_contra h; have : col a b c x = 0 := by omega
      simp only [this, zero_add] at h2; omega
    · by_contra h; have : col a b c x = a := by omega
      rw [this] at h1; omega
  · rintro ⟨e1, e2⟩
    exact ⟨le_trans (off_mono b c e1) h1, lt_of_lt_of_le h2 (off_mono b c (by omega))⟩

/-- Positions are ordered lexicographically by (column, level). -/
lemma lex_of_lt (ha : 1 ≤ a) {x y : ℕ} (hy : y < (liss a b c).N) (hxy : x < y) :
    col a b c x < col a b c y ∨
      (col a b c x = col a b c y ∧ ((liss a b c).ev x).lvl < ((liss a b c).ev y).lvl) := by
  have hx : x < (liss a b c).N := lt_trans hxy hy
  have hcx := off_col_le a b c x
  have hcy := off_col_le a b c y
  have hx2 := lt_off_col_succ a b c (by rwa [liss_N a b c ha] at hx)
  have hy2 := lt_off_col_succ a b c (by rwa [liss_N a b c ha] at hy)
  rcases lt_trichotomy (col a b c x) (col a b c y) with h | h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    rw [lvl_col ha hx, lvl_col ha hy, h]
    rw [h] at hcx hx2
    rw [off_succ] at hx2 hy2
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    have hp := List.pairwise_iff_getElem.mp (P_pairwise (c + col a b c y) b)
    have := hp (x - off b c (col a b c y)) (y - off b c (col a b c y)) (by unfold colL at hy2; omega)
      (by unfold colL at hy2; omega) (by omega)
    unfold colL; omega
  · exfalso
    have := off_mono b c (show col a b c y + 1 ≤ col a b c x by omega)
    omega

lemma exists_pos (ha : 1 ≤ a) {J l : ℕ} (hJ : J ≤ a) (hl1 : 1 ≤ l) (hl2 : l + 1 ≤ b)
    (hl3 : l % 2 = (c + J) % 2) :
    ∃ x, x < (liss a b c).N ∧ col a b c x = J ∧ ((liss a b c).ev x).lvl = l := by
  have hmem : l ∈ colL b c J := by
    simp only [colL, P, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
    exact ⟨⟨l - 1, by omega, by omega⟩, hl3⟩
  obtain ⟨k, hk, hkl⟩ := List.mem_iff_getElem.mp hmem
  have hxN : off b c J + k < off b c (J + 1) := by rw [off_succ]; omega
  have hN : off b c (J + 1) ≤ (liss a b c).N := by rw [liss_N a b c ha]; exact off_mono b c (by omega)
  have hc := col_unique a b c hJ (Nat.le_add_right _ k) hxN
  refine ⟨off b c J + k, by omega, hc, ?_⟩
  rw [lvl_col ha (by omega), hc, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hk, hkl]

end liss

end QuiverMutation.FPSTDec
