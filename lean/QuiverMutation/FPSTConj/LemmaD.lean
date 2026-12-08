import QuiverMutation.FPSTConj.LemmaA

/-!
# Lemma D: the quivers of the `D_n` divides

FPST Prop. 18.7 (Callahan, Chislenko; FPST Fig. 65): the divides of real morsifications of `D_n` are the
transversal overlays of an `A_{n-3}` divide (two strands, `K` crossings, ends capped or open) and a line crossing
both strands once. As a scannable divide with `3` strands, the line is the strand that starts at the bottom and
ends at the top: `dDiv K EL ER j` has events
`[cap 2 if EL] ++ [node 2]^j ++ [node 1 (p), node 2 (q)] ++ [node 1]^(K-j) ++ [cap 1 if ER]`:
the line crosses the chain between its `j`-th and `(j+1)`-st crossings (`0 ≤ j ≤ K`), i.e. inside the region
`R` of the chain there (a bigon, a cap region, or — for `j = 0` with an open left end, or `j = K` with an open
right end — across the two free tails).

* `DDiv.quiver_eq`: if the line cuts a region (`EL ∨ 1 ≤ j` and `ER ∨ j < K`), `Q(dDiv K EL ER j)` is exactly FPC's
  `dq m c` (`m = 2K + EL + ER`, `c = EL + 2j - 1`) after an explicit relabelling: `p, q ↦ 0, 1`, the main path
  `… N_j, R_L, R_R, N_{j+1} …` (with `R_L = P c`, `R_R = P (c+1)`) `↦ 2, 3, …`.
* the tails cases: `dtails`.
This is FPC's Lemma D (`docs/formalization-survey/fpst/DECIDABILITY-NOTE.md`), now proved for all `K, j`.
-/

namespace QuiverMutation.FPSTConj

open FPSTData

/-- The `D_n` divide: an `A_{n-3}` chain (`K` crossings, caps iff `EL`/`ER`) crossed by a line between the
`j`-th and `(j+1)`-st crossings. -/
def dDiv (K : ℕ) (EL ER : Bool) (j : ℕ) : ScanDivide :=
  ⟨if EL then [2] else [], List.replicate j 2 ++ [1, 2] ++ List.replicate (K - j) 1, if ER then [1] else []⟩

namespace DDiv

variable {K : ℕ} {EL ER : Bool} {j : ℕ}

lemma L_len (EL : Bool) (a : ℕ) : (if EL then [a] else ([] : List ℕ)).length = EL.toNat := by cases EL <;> rfl

lemma N_eq (hj : j ≤ K) : (dDiv K EL ER j).N = EL.toNat + K + 2 + ER.toNat := by
  simp only [dDiv, ScanDivide.N, L_len, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]; omega

lemma getD_rep (K x a d : ℕ) : (List.replicate K a).getD x d = if x < K then a else d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> simp

lemma w_getD (_hj : j ≤ K) (i : ℕ) (hi : i < K + 2) :
    (List.replicate j 2 ++ [1, 2] ++ List.replicate (K - j) 1).getD i 0 =
      if i < j then 2 else if i = j then 1 else if i = j + 1 then 2 else 1 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_append]
  simp only [List.length_replicate, List.length_cons, List.length_nil, List.length_append,
    List.getElem?_replicate]
  split_ifs <;> simp_all <;> (try (rcases (show i - j = 0 ∨ i - j = 1 by omega) with h | h <;> simp [h] <;> omega))
    <;> omega

lemma cap_getD (EL : Bool) (a x : ℕ) (hx : x < EL.toNat) : (if EL then [a] else ([] : List ℕ)).getD x 0 = a := by
  cases EL
  · simp at hx
  · simp at hx; subst hx; rfl

lemma L_eq : (dDiv K EL ER j).L = if EL then [2] else [] := rfl
lemma w_eq : (dDiv K EL ER j).w = List.replicate j 2 ++ [1, 2] ++ List.replicate (K - j) 1 := rfl
lemma R_eq : (dDiv K EL ER j).R = if ER then [1] else [] := rfl

lemma w_len (hj : j ≤ K) : (dDiv K EL ER j).w.length = K + 2 := by
  rw [w_eq]; simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega

/-- Levels of the events. -/
lemma lvl_eq (hj : j ≤ K) {x : ℕ} (hx : x < (dDiv K EL ER j).N) :
    ((dDiv K EL ER j).ev x).lvl =
      if x < EL.toNat + j then 2 else if x = EL.toNat + j then 1 else if x = EL.toNat + j + 1 then 2 else 1 := by
  rw [N_eq hj] at hx
  unfold ScanDivide.ev
  have hL : (dDiv K EL ER j).L.length = EL.toNat := by rw [L_eq]; exact L_len EL 2
  rw [hL, w_len hj]
  by_cases h1 : x < EL.toNat
  · rw [if_pos h1, L_eq, cap_getD _ _ _ h1, if_pos (by omega)]
  · rw [if_neg h1]
    by_cases h2 : x < EL.toNat + (K + 2)
    · rw [if_pos h2, w_eq, w_getD hj _ (by omega)]
      dsimp only
      split_ifs <;> omega
    · rw [if_neg h2]
      have hw := w_len hj (EL := EL) (ER := ER)
      have hc : x - EL.toNat - (K + 2) < ER.toNat := by omega
      rw [R_eq, cap_getD _ _ _ hc, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma node_iff (hj : j ≤ K) (x : ℕ) :
    ((dDiv K EL ER j).ev x).node = true ↔ EL.toNat ≤ x ∧ x < EL.toNat + K + 2 := by
  rw [ScanDivide.ev_node_iff]
  simp only [dDiv, L_len, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

lemma hasPrev_iff (hj : j ≤ K) {e : ℕ} (he : e < (dDiv K EL ER j).N) :
    HasPrev (dDiv K EL ER j).ev e ↔ (1 ≤ e ∧ e < EL.toNat + j) ∨ (e = EL.toNat + j + 1 ∧ 1 ≤ EL.toNat + j) ∨
      EL.toNat + j + 2 ≤ e := by
  have hN := N_eq hj (EL := EL) (ER := ER)
  constructor
  · rintro ⟨p, hp, hl⟩
    rw [lvl_eq hj (by omega), lvl_eq hj he] at hl
    split_ifs at hl <;> omega
  · intro h
    rcases h with h | h | h
    · exact hasPrev_of (p := e - 1) (by omega) (by rw [lvl_eq hj (by omega), lvl_eq hj he]; split_ifs <;> omega)
    · exact hasPrev_of (p := e - 2) (by omega) (by rw [lvl_eq hj (by omega), lvl_eq hj he]; split_ifs <;> omega)
    · exact hasPrev_of (p := if e = EL.toNat + j + 2 then e - 2 else e - 1) (by split_ifs <;> omega)
        (by rw [lvl_eq hj (by split_ifs <;> omega), lvl_eq hj he]; split_ifs <;> omega)

lemma prv_eq (hj : j ≤ K) {e : ℕ} (he : e < (dDiv K EL ER j).N) (hp : HasPrev (dDiv K EL ER j).ev e) :
    prv (dDiv K EL ER j).ev e =
      if e = EL.toNat + j + 1 then EL.toNat + j - 1 else if e = EL.toNat + j + 2 then EL.toNat + j else e - 1 := by
  have hN := N_eq hj (EL := EL) (ER := ER)
  have hc := (hasPrev_iff hj he).1 hp
  apply prv_eq_of
  · split_ifs <;> omega
  · rw [lvl_eq hj (by split_ifs <;> omega), lvl_eq hj he]; split_ifs <;> omega
  · intro q hq hqe
    rw [lvl_eq hj (by omega), lvl_eq hj he]
    split_ifs at hq ⊢ <;> omega

lemma NR_iff (hj : j ≤ K) {x e : ℕ} (hx : x < (dDiv K EL ER j).N) (he : e < (dDiv K EL ER j).N)
    (hp : HasPrev (dDiv K EL ER j).ev e) :
    NR (dDiv K EL ER j).ev x e ↔ (x = e ∨ x + 1 = e ∨
      ((e = EL.toNat + j + 1 ∨ e = EL.toNat + j + 2) ∧ x + 2 = e)) := by
  have hc := (hasPrev_iff hj he).1 hp
  unfold NR
  rw [lvl_eq hj hx, lvl_eq hj he, prv_eq hj he hp]
  split_ifs <;> omega

lemma RR_iff (hj : j ≤ K) {e f : ℕ} (he : e < (dDiv K EL ER j).N) (hf : f < (dDiv K EL ER j).N)
    (hpe : HasPrev (dDiv K EL ER j).ev e) (hpf : HasPrev (dDiv K EL ER j).ev f) :
    RR (dDiv K EL ER j).ev e f ↔ (e = EL.toNat + j + 2 ∧ f = EL.toNat + j + 1) := by
  have hce := (hasPrev_iff hj he).1 hpe
  have hcf := (hasPrev_iff hj hf).1 hpf
  unfold RR
  rw [lvl_eq hj he, lvl_eq hj hf, prv_eq hj he hpe, prv_eq hj hf hpf]
  split_ifs <;> omega

lemma sgn_lvl (hj : j ≤ K) {e : ℕ} (he : e < (dDiv K EL ER j).N) :
    sgn ((dDiv K EL ER j).ev e).lvl = if e < EL.toNat + j ∨ e = EL.toNat + j + 1 then 1 else -1 := by
  rw [lvl_eq hj he]; unfold sgn; split_ifs <;> omega

/-! ### The regular case: the line cuts a region -/

/-- Label `t` ↦ vertex `(isNode, position)`: `0 ↦ p`, `1 ↦ q`, `2 + u ↦ P u` along the main path. -/
def posD (EL : Bool) (j t : ℕ) : Bool × ℕ :=
  if t = 0 then (true, EL.toNat + j) else if t = 1 then (true, EL.toNat + j + 1)
  else if t - 2 < EL.toNat + 2 * j - 1 then
    (if (t - 2 + EL.toNat) % 2 = 0 then (true, (t - 2 + EL.toNat) / 2) else (false, (t - 2 + EL.toNat + 1) / 2))
  else if t - 2 = EL.toNat + 2 * j - 1 then (false, EL.toNat + j + 1)
  else if (t - 2 + EL.toNat) % 2 = 1 then (true, (t - 2 + EL.toNat + 3) / 2)
  else (false, (t - 2 + EL.toNat + 4) / 2)

/-- Inverse of `posD`. -/
def labD (EL : Bool) (j : ℕ) (v : Bool × ℕ) : ℕ :=
  if v.1 then
    (if v.2 = EL.toNat + j then 0 else if v.2 = EL.toNat + j + 1 then 1
     else if v.2 < EL.toNat + j then 2 + 2 * v.2 - EL.toNat else 2 + 2 * v.2 - EL.toNat - 3)
  else
    (if v.2 = EL.toNat + j + 1 then 2 + (EL.toNat + 2 * j - 1)
     else if v.2 < EL.toNat + j then 2 + 2 * v.2 - 1 - EL.toNat else 2 + 2 * v.2 - EL.toNat - 4)

/-- Number of vertices of a `D_n` divide quiver. -/
def nD (K : ℕ) (EL ER : Bool) : ℕ := 2 * K + EL.toNat + ER.toNat + 2

lemma posD_valid (hj : j ≤ K) (hreg : 1 ≤ EL.toNat + j) (hreg' : j + 1 ≤ K + ER.toNat) {t : ℕ}
    (ht : t < nD K EL ER) :
    (posD EL j t).2 < (dDiv K EL ER j).N ∧
      (if (posD EL j t).1 then ((dDiv K EL ER j).ev (posD EL j t).2).node = true
       else HasPrev (dDiv K EL ER j).ev (posD EL j t).2) := by
  have hN := N_eq hj (EL := EL) (ER := ER)
  have h0 := Chain.toNat_le EL
  have h1 := Chain.toNat_le ER
  unfold nD at ht
  refine ⟨?_, ?_⟩
  · unfold posD; split_ifs <;> simp only <;> omega
  · unfold posD
    split_ifs with h2 h3 h4 h5 h6 h7 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      first
      | contradiction
      | (rw [node_iff hj]; omega)
      | (rw [hasPrev_iff hj (by omega)]; omega)

lemma labD_lt (hj : j ≤ K) (hreg : 1 ≤ EL.toNat + j) (hreg' : j + 1 ≤ K + ER.toNat) {v : Bool × ℕ}
    (hv : v.2 < (dDiv K EL ER j).N)
    (hv' : if v.1 then ((dDiv K EL ER j).ev v.2).node = true else HasPrev (dDiv K EL ER j).ev v.2) :
    labD EL j v < nD K EL ER := by
  have hN := N_eq hj (EL := EL) (ER := ER)
  have h0 := Chain.toNat_le EL
  have h1 := Chain.toNat_le ER
  obtain ⟨b, x⟩ := v
  unfold nD labD
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hv' ⊢
    rw [hasPrev_iff hj hv] at hv'
    simp only at hv
    split_ifs <;> omega
  · simp only [↓reduceIte] at hv' ⊢
    rw [node_iff hj] at hv'
    simp only at hv
    split_ifs <;> omega

lemma labD_posD (hreg : 1 ≤ EL.toNat + j) {t : ℕ} :
    labD EL j (posD EL j t) = t := by
  have h0 := Chain.toNat_le EL
  unfold posD
  split_ifs <;> simp only [labD, ↓reduceIte, Bool.false_eq_true] <;> (try split_ifs) <;> omega

lemma posD_labD (hj : j ≤ K) (hreg : 1 ≤ EL.toNat + j) {v : Bool × ℕ}
    (hv : v.2 < (dDiv K EL ER j).N)
    (hv' : if v.1 then ((dDiv K EL ER j).ev v.2).node = true else HasPrev (dDiv K EL ER j).ev v.2) :
    posD EL j (labD EL j v) = v := by
  have hN := N_eq hj (EL := EL) (ER := ER)
  obtain ⟨b, x⟩ := v
  simp only at hv
  have hx2 : x < EL.toNat + K + 2 + ER.toNat := hN ▸ hv
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hv'
    rw [hasPrev_iff hj hv] at hv'
    clear hv hN
    unfold labD posD
    cases EL <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true] at hv' hx2 hreg ⊢ <;>
      split_ifs <;> first | contradiction | (exfalso; omega) | (refine Prod.ext ?_ ?_ <;> dsimp only <;> first | rfl | omega)
  · simp only [↓reduceIte] at hv'
    rw [node_iff hj] at hv'
    clear hv hN
    unfold labD
    simp only [↓reduceIte]
    cases EL <;> simp only [Bool.toNat_false, Bool.toNat_true] at hv' hx2 hreg ⊢ <;>
      split_ifs <;> simp only [posD, Bool.toNat_false, Bool.toNat_true] <;> (try split_ifs) <;>
      first | contradiction | (exfalso; omega) | (refine Prod.ext ?_ ?_ <;> dsimp only <;> first | rfl | omega)

/-- Closed form of the quiver entries (positions; `a` = position of `p`). -/
def qvD (a : ℕ) : Bool × ℕ → Bool × ℕ → ℤ
  | (true, x), (false, e) =>
    if x = e ∨ x + 1 = e ∨ ((e = a + 1 ∨ e = a + 2) ∧ x + 2 = e) then (if e < a ∨ e = a + 1 then 1 else -1) else 0
  | (false, e), (true, x) =>
    if x = e ∨ x + 1 = e ∨ ((e = a + 1 ∨ e = a + 2) ∧ x + 2 = e) then (if e < a ∨ e = a + 1 then -1 else 1) else 0
  | (false, e), (false, f) => (if e = a + 1 ∧ f = a + 2 then 1 else 0) - (if e = a + 2 ∧ f = a + 1 then 1 else 0)
  | (true, _), (true, _) => 0

lemma qv_eq_qvD (hj : j ≤ K) {u v : Bool × ℕ} (hu : u.2 < (dDiv K EL ER j).N)
    (hu' : if u.1 then ((dDiv K EL ER j).ev u.2).node = true else HasPrev (dDiv K EL ER j).ev u.2)
    (hv : v.2 < (dDiv K EL ER j).N)
    (hv' : if v.1 then ((dDiv K EL ER j).ev v.2).node = true else HasPrev (dDiv K EL ER j).ev v.2) :
    qv (dDiv K EL ER j).ev u v = qvD (EL.toNat + j) u v := by
  obtain ⟨b, x⟩ := u
  obtain ⟨b', y⟩ := v
  simp only at hu hv
  cases b <;> cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte] at hu' hv' <;> simp only [qv, qvD]
  · rw [if_congr (RR_iff hj hu hv hu' hv') rfl rfl, if_congr (RR_iff hj hv hu hv' hu') rfl rfl,
      sgn_lvl hj hu, sgn_lvl hj hv]
    split_ifs <;> omega
  · rw [if_congr (NR_iff hj hv hu hu') rfl rfl, sgn_lvl hj hu]
    split_ifs <;> omega
  · rw [if_congr (NR_iff hj hu hv hv') rfl rfl, sgn_lvl hj hv]

lemma dl_low (m c t t' : ℕ) (ht : t ≤ 1) :
    dl m c t t' = if t' = c + 2 then 1 else if t' = c + 3 then -1 else 0 := by
  simp only [dl, if_pos ht]

lemma dl_low' (m c t t' : ℕ) (ht : 2 ≤ t) (ht' : t' ≤ 1) :
    dl m c t t' = if t = c + 2 then -1 else if t = c + 3 then 1 else 0 := by
  simp only [dl, if_neg (show ¬ t ≤ 1 by omega), if_pos ht']

lemma dl_high (m c t t' : ℕ) (ht : 2 ≤ t) (ht' : 2 ≤ t') :
    dl m c t t' = if t' = t + 1 then dV m c (t - 2) else if t = t' + 1 then -dV m c (t' - 2) else 0 := by
  simp only [dl, if_neg (show ¬ t ≤ 1 by omega), if_neg (show ¬ t' ≤ 1 by omega)]

/-- `p` and `q` against the main path. -/
lemma qvD_pq (hreg : 1 ≤ EL.toNat + j) {x t' : ℕ} (hx : x = EL.toNat + j ∨ x = EL.toNat + j + 1)
    (ht2 : 2 ≤ t') :
    qvD (EL.toNat + j) (true, x) (posD EL j t') =
      if t' = EL.toNat + 2 * j - 1 + 2 then 1 else if t' = EL.toNat + 2 * j - 1 + 3 then -1 else 0 := by
  have h0 := Chain.toNat_le EL
  unfold posD
  rw [if_neg (by omega), if_neg (by omega)]
  split_ifs <;> simp only [qvD] <;> (try split_ifs) <;> (try omega) <;> (simp only [true_or, or_true, not_or, not_true_eq_false, and_true, true_and, false_or, or_false, not_false_eq_true, and_false, false_and] at * <;> first | contradiction | omega)

lemma qvD_pq' (hreg : 1 ≤ EL.toNat + j) {x t : ℕ} (hx : x = EL.toNat + j ∨ x = EL.toNat + j + 1)
    (ht2 : 2 ≤ t) :
    qvD (EL.toNat + j) (posD EL j t) (true, x) =
      if t = EL.toNat + 2 * j - 1 + 2 then -1 else if t = EL.toNat + 2 * j - 1 + 3 then 1 else 0 := by
  have h0 := Chain.toNat_le EL
  unfold posD
  rw [if_neg (by omega), if_neg (by omega)]
  split_ifs <;> simp only [qvD] <;> (try split_ifs) <;> (try omega) <;> (simp only [true_or, or_true, not_or, not_true_eq_false, and_true, true_and, false_or, or_false, not_false_eq_true, and_false, false_and] at * <;> first | contradiction | omega)

set_option maxHeartbeats 2000000 in
/-- The main path against itself. -/
lemma qvD_path (hreg : 1 ≤ EL.toNat + j) (hreg' : j + 1 ≤ K + ER.toNat) {t t' : ℕ}
    (ht : t < nD K EL ER) (ht' : t' < nD K EL ER) (ht2 : 2 ≤ t) (ht2' : 2 ≤ t') :
    qvD (EL.toNat + j) (posD EL j t) (posD EL j t') =
      if t' = t + 1 then dV (2 * K + EL.toNat + ER.toNat) (EL.toNat + 2 * j - 1) (t - 2)
      else if t = t' + 1 then -dV (2 * K + EL.toNat + ER.toNat) (EL.toNat + 2 * j - 1) (t' - 2) else 0 := by
  have h0 := Chain.toNat_le EL
  have h1 := Chain.toNat_le ER
  unfold nD at ht ht'
  unfold posD
  rw [if_neg (by omega), if_neg (by omega), if_neg (show ¬ t' = 0 by omega), if_neg (show ¬ t' = 1 by omega)]
  simp only [dV, gs]
  split_ifs <;> simp only [qvD] <;> (try split_ifs) <;> (try omega) <;> (simp only [true_or, or_true, not_or, not_true_eq_false, and_true, true_and, false_or, or_false, not_false_eq_true, and_false, false_and] at * <;> first | contradiction | omega)

lemma qvD_posD (hreg : 1 ≤ EL.toNat + j) (hreg' : j + 1 ≤ K + ER.toNat) {t t' : ℕ}
    (ht : t < nD K EL ER) (ht' : t' < nD K EL ER) :
    qvD (EL.toNat + j) (posD EL j t) (posD EL j t') =
      dl (2 * K + EL.toNat + ER.toNat) (EL.toNat + 2 * j - 1) t t' := by
  by_cases h1 : t ≤ 1 <;> by_cases h2 : t' ≤ 1
  · rw [dl_low _ _ _ _ h1, if_neg (by omega), if_neg (by omega)]
    interval_cases t <;> interval_cases t' <;> simp [posD, qvD]
  · rw [dl_low _ _ _ _ h1]
    interval_cases t
    · rw [show posD EL j 0 = (true, EL.toNat + j) by simp [posD]]; exact qvD_pq hreg (Or.inl rfl) (by omega)
    · rw [show posD EL j 1 = (true, EL.toNat + j + 1) by simp [posD]]; exact qvD_pq hreg (Or.inr rfl) (by omega)
  · rw [dl_low' _ _ _ _ (by omega) h2]
    interval_cases t'
    · rw [show posD EL j 0 = (true, EL.toNat + j) by simp [posD]]; exact qvD_pq' hreg (Or.inl rfl) (by omega)
    · rw [show posD EL j 1 = (true, EL.toNat + j + 1) by simp [posD]]; exact qvD_pq' hreg (Or.inr rfl) (by omega)
  · rw [dl_high _ _ _ _ (by omega) (by omega)]
    exact qvD_path hreg hreg' ht ht' (by omega) (by omega)

variable (K EL ER j) in
/-- The relabelling `Fin n ≃ vertices of Q(dDiv K EL ER j)` (line through a region). -/
def equivD (hj : j ≤ K) (hreg : 1 ≤ EL.toNat + j) (hreg' : j + 1 ≤ K + ER.toNat) :
    Fin (nD K EL ER) ≃ (dDiv K EL ER j).V where
  toFun t := ⟨((posD EL j t).1, ⟨(posD EL j t).2, (posD_valid hj hreg hreg' t.2).1⟩),
    (posD_valid hj hreg hreg' t.2).2⟩
  invFun v := ⟨labD EL j (v.1.1, v.1.2.1), labD_lt hj hreg hreg' (v := (v.1.1, v.1.2.1)) v.1.2.2 v.2⟩
  left_inv t := Fin.ext (labD_posD hreg)
  right_inv v := by
    obtain ⟨⟨b, x, hx⟩, hv⟩ := v
    have h := posD_labD (K := K) (ER := ER) hj hreg (v := (b, x)) hx hv
    apply Subtype.ext
    simp only [h]

/-- **Lemma D.** The quiver of the `D_n` divide whose line cuts a region is exactly FPC's `dq m c`
(`m = 2K + EL + ER`, `c = EL + 2j - 1`), after the relabelling `equivD`. -/
theorem quiver_eq (hj : j ≤ K) (hreg : 1 ≤ EL.toNat + j) (hreg' : j + 1 ≤ K + ER.toNat) :
    (dDiv K EL ER j).quiver.submatrix (equivD K EL ER j hj hreg hreg') (equivD K EL ER j hj hreg hreg') =
      dq (2 * K + EL.toNat + ER.toNat) (EL.toNat + 2 * j - 1) := by
  ext t t'
  simp only [Matrix.submatrix_apply, ScanDivide.quiver, scanQuiver, equivD, Equiv.coe_fn_mk]
  rw [qv_eq_qvD hj (posD_valid hj hreg hreg' t.2).1 (posD_valid hj hreg hreg' t.2).2
    (posD_valid hj hreg hreg' t'.2).1 (posD_valid hj hreg hreg' t'.2).2]
  exact qvD_posD hreg hreg' t.2 t'.2

/-! ### The tails cases -/

/-- Labels of the left-tails divide (`EL = false`, `j = 0`), in the labels of `dtails n`: fork `T ↦ n-3`,
`p, q ↦ n-2, n-1`, the path from `T` decreasing to `0`. -/
def posL (n t : ℕ) : Bool × ℕ :=
  if t = n - 2 then (true, 0) else if t = n - 1 then (true, 1)
  else if (n - 3 - t) % 2 = 0 then (false, (n - 3 - t) / 2 + 2) else (true, (n - 3 - t + 3) / 2)

/-- Labels of the right-tails divide (`ER = false`, `j = K`), `a` = position of `p`. -/
def posR (n a t : ℕ) : Bool × ℕ :=
  if t = n - 2 then (true, a) else if t = n - 1 then (true, a + 1)
  else if t = n - 3 then (false, a + 1)
  else if (n - 3 - t) % 2 = 1 then (true, a - (n - 3 - t + 1) / 2) else (false, a - (n - 3 - t) / 2)

lemma odl_eq (n : ℕ) (x y : ℕ) :
    odl n (fun i => decide ((i + n) % 2 = 0) && decide (i + 4 ≤ n)) false x y =
      if y = x + 1 ∧ y + 2 ≤ n then (if (x + n) % 2 = 0 ∧ x + 4 ≤ n then 1 else -1)
      else if x = y + 1 ∧ x + 2 ≤ n then (if (y + n) % 2 = 0 ∧ y + 4 ≤ n then -1 else 1)
      else if x + 3 = n ∧ y + 1 = n then -1
      else if y + 3 = n ∧ x + 1 = n then 1 else 0 := by
  unfold odl; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]

set_option maxHeartbeats 2000000 in
lemma qvD_posL (hK : 1 ≤ K) {t t' : ℕ} (ht : t < nD K false ER) (ht' : t' < nD K false ER) :
    qvD 0 (posL (nD K false ER) t) (posL (nD K false ER) t') =
      -odl (nD K false ER) (fun i => decide ((i + nD K false ER) % 2 = 0) && decide (i + 4 ≤ nD K false ER))
        false t t' := by
  rw [odl_eq]
  unfold nD at *
  simp only [Bool.toNat_false] at *
  unfold posL
  split_ifs <;> simp only [qvD] <;> (try split_ifs) <;> (try omega) <;>
    (simp only [true_or, or_true, not_or, not_true_eq_false, and_true, true_and, false_or, or_false,
      not_false_eq_true, and_false, false_and, neg_neg, neg_zero] at * <;> first | contradiction | omega)

set_option maxHeartbeats 2000000 in
lemma qvD_posR_path {n a t t' : ℕ} (hn : n = 2 * a + 2 ∨ n = 2 * a + 1) (ha : 1 ≤ a) (ht : t + 3 ≤ n)
    (ht' : t' + 3 ≤ n) :
    qvD a (posR n a t) (posR n a t') =
      if t' = t + 1 then (if (t + n) % 2 = 0 ∧ t + 4 ≤ n then 1 else -1)
      else if t = t' + 1 then (if (t' + n) % 2 = 0 ∧ t' + 4 ≤ n then -1 else 1) else 0 := by
  unfold posR
  rw [if_neg (by omega), if_neg (by omega), if_neg (show ¬ t' = n - 2 by omega),
    if_neg (show ¬ t' = n - 1 by omega)]
  split_ifs <;> simp only [qvD] <;> (try split_ifs) <;> (try omega) <;>
    (simp only [true_or, or_true, not_or, not_true_eq_false, and_true, true_and, false_or, or_false,
      not_false_eq_true, and_false, false_and, neg_neg, neg_zero] at * <;> first | contradiction | omega)

lemma qvD_posR_pq {n a x t' : ℕ} (hn : n = 2 * a + 2 ∨ n = 2 * a + 1) (ha : 1 ≤ a) (hx : x = a ∨ x = a + 1)
    (ht' : t' + 3 ≤ n) : qvD a (true, x) (posR n a t') = if t' = n - 3 then 1 else 0 := by
  unfold posR
  rw [if_neg (by omega), if_neg (by omega)]
  split_ifs <;> simp only [qvD] <;> (try split_ifs) <;> (try omega) <;>
    (simp only [true_or, or_true, not_or, not_true_eq_false, and_true, true_and, false_or, or_false,
      not_false_eq_true, and_false, false_and, neg_neg, neg_zero] at * <;> first | contradiction | omega)

lemma qvD_posR_pq' {n a x t : ℕ} (hn : n = 2 * a + 2 ∨ n = 2 * a + 1) (ha : 1 ≤ a) (hx : x = a ∨ x = a + 1)
    (ht : t + 3 ≤ n) : qvD a (posR n a t) (true, x) = if t = n - 3 then -1 else 0 := by
  unfold posR
  rw [if_neg (by omega), if_neg (by omega)]
  split_ifs <;> simp only [qvD] <;> (try split_ifs) <;> (try omega) <;>
    (simp only [true_or, or_true, not_or, not_true_eq_false, and_true, true_and, false_or, or_false,
      not_false_eq_true, and_false, false_and, neg_neg, neg_zero] at * <;> first | contradiction | omega)

lemma qvD_posR (hK : 1 ≤ K) {t t' : ℕ} (ht : t < nD K EL false) (ht' : t' < nD K EL false) :
    qvD (EL.toNat + K) (posR (nD K EL false) (EL.toNat + K) t) (posR (nD K EL false) (EL.toNat + K) t') =
      odl (nD K EL false) (fun i => decide ((i + nD K EL false) % 2 = 0) && decide (i + 4 ≤ nD K EL false))
        false t t' := by
  rw [odl_eq]
  have h0 := Chain.toNat_le EL
  have hn : nD K EL false = 2 * (EL.toNat + K) + 2 ∨ nD K EL false = 2 * (EL.toNat + K) + 1 := by
    unfold nD; simp only [Bool.toNat_false]; omega
  have ha : 1 ≤ EL.toNat + K := by omega
  generalize nD K EL false = n at *
  generalize EL.toNat + K = a at *
  by_cases h1 : t + 3 ≤ n <;> by_cases h2 : t' + 3 ≤ n
  · rw [qvD_posR_path hn ha h1 h2]
    split_ifs <;> omega
  · have hq : posR n a t' = (true, if t' = n - 2 then a else a + 1) := by
      unfold posR; split_ifs <;> first | rfl | omega
    rw [hq, qvD_posR_pq' hn ha (by split_ifs <;> omega) h1]
    split_ifs <;> omega
  · have hq : posR n a t = (true, if t = n - 2 then a else a + 1) := by
      unfold posR; split_ifs <;> first | rfl | omega
    rw [hq, qvD_posR_pq hn ha (by split_ifs <;> omega) h2]
    split_ifs <;> omega
  · have hq : posR n a t = (true, if t = n - 2 then a else a + 1) := by
      unfold posR; split_ifs <;> first | rfl | omega
    have hq' : posR n a t' = (true, if t' = n - 2 then a else a + 1) := by
      unfold posR; split_ifs <;> first | rfl | omega
    rw [hq, hq']
    simp only [qvD]
    split_ifs <;> omega

lemma posL_valid (hK : 1 ≤ K) {t : ℕ} (ht : t < nD K false ER) :
    (posL (nD K false ER) t).2 < (dDiv K false ER 0).N ∧
      (if (posL (nD K false ER) t).1 then ((dDiv K false ER 0).ev (posL (nD K false ER) t).2).node = true
       else HasPrev (dDiv K false ER 0).ev (posL (nD K false ER) t).2) := by
  have hN := N_eq (Nat.zero_le K) (EL := false) (ER := ER)
  have h1 := Chain.toNat_le ER
  simp only [Bool.toNat_false] at hN
  unfold nD at ht; simp only [Bool.toNat_false] at ht
  refine ⟨?_, ?_⟩
  · unfold posL nD; simp only [Bool.toNat_false]; split_ifs <;> simp only <;> omega
  · unfold posL nD; simp only [Bool.toNat_false]
    split_ifs <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      first
      | contradiction
      | (rw [node_iff (Nat.zero_le K)]; simp only [Bool.toNat_false]; omega)
      | (rw [hasPrev_iff (Nat.zero_le K) (by omega)]; simp only [Bool.toNat_false]; omega)

lemma posR_valid (hK : 1 ≤ K) {t : ℕ} (ht : t < nD K EL false) :
    (posR (nD K EL false) (EL.toNat + K) t).2 < (dDiv K EL false K).N ∧
      (if (posR (nD K EL false) (EL.toNat + K) t).1 then
        ((dDiv K EL false K).ev (posR (nD K EL false) (EL.toNat + K) t).2).node = true
       else HasPrev (dDiv K EL false K).ev (posR (nD K EL false) (EL.toNat + K) t).2) := by
  have hN := N_eq (le_refl K) (EL := EL) (ER := false)
  have h0 := Chain.toNat_le EL
  simp only [Bool.toNat_false] at hN
  unfold nD at ht; simp only [Bool.toNat_false] at ht
  refine ⟨?_, ?_⟩
  · unfold posR nD; simp only [Bool.toNat_false]; split_ifs <;> simp only <;> omega
  · unfold posR nD; simp only [Bool.toNat_false]
    split_ifs <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      first
      | contradiction
      | (rw [node_iff (le_refl K)]; omega)
      | (rw [hasPrev_iff (le_refl K) (by omega)]; omega)

/-- Inverse of `posL`. -/
def labL (n : ℕ) (v : Bool × ℕ) : ℕ :=
  if v.1 then (if v.2 = 0 then n - 2 else if v.2 = 1 then n - 1 else n - 2 * v.2) else n + 1 - 2 * v.2

/-- Inverse of `posR`. -/
def labR (n a : ℕ) (v : Bool × ℕ) : ℕ :=
  if v.1 then (if v.2 = a then n - 2 else if v.2 = a + 1 then n - 1 else n - 2 - 2 * (a - v.2))
  else (if v.2 = a + 1 then n - 3 else n - 3 - 2 * (a - v.2))

lemma labL_posL {n t : ℕ} (hn : 4 ≤ n) (ht : t < n) : labL n (posL n t) = t := by
  unfold posL
  split_ifs <;> simp only [labL, ↓reduceIte, Bool.false_eq_true] <;> (try split_ifs) <;> first | contradiction | omega

lemma labR_posR {n a t : ℕ} (hn : n = 2 * a + 2 ∨ n = 2 * a + 1) (ha : 1 ≤ a) (ht : t < n) :
    labR n a (posR n a t) = t := by
  unfold posR
  split_ifs <;> simp only [labR, ↓reduceIte, Bool.false_eq_true] <;> (try split_ifs) <;> first | contradiction | omega

lemma labL_lt (hK : 1 ≤ K) {v : Bool × ℕ} (hv : v.2 < (dDiv K false ER 0).N)
    (hv' : if v.1 then ((dDiv K false ER 0).ev v.2).node = true else HasPrev (dDiv K false ER 0).ev v.2) :
    labL (nD K false ER) v < nD K false ER := by
  have hN := N_eq (Nat.zero_le K) (EL := false) (ER := ER)
  simp only [Bool.toNat_false] at hN
  obtain ⟨b, x⟩ := v
  simp only at hv
  unfold labL nD; simp only [Bool.toNat_false]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hv' ⊢
    rw [hasPrev_iff (Nat.zero_le K) hv] at hv'; simp only [Bool.toNat_false] at hv'; omega
  · simp only [↓reduceIte] at hv' ⊢
    rw [node_iff (Nat.zero_le K)] at hv'; simp only [Bool.toNat_false] at hv'
    split_ifs <;> omega

lemma posL_labL (hK : 1 ≤ K) {v : Bool × ℕ} (hv : v.2 < (dDiv K false ER 0).N)
    (hv' : if v.1 then ((dDiv K false ER 0).ev v.2).node = true else HasPrev (dDiv K false ER 0).ev v.2) :
    posL (nD K false ER) (labL (nD K false ER) v) = v := by
  have hN := N_eq (Nat.zero_le K) (EL := false) (ER := ER)
  simp only [Bool.toNat_false] at hN
  obtain ⟨b, x⟩ := v
  simp only at hv
  have hx2 : x < K + 2 + ER.toNat := by omega
  have hn : nD K false ER = 2 * K + ER.toNat + 2 := by unfold nD; simp
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hv'
    rw [hasPrev_iff (Nat.zero_le K) hv] at hv'; simp only [Bool.toNat_false] at hv'
    clear hv hN
    rw [hn]; unfold labL; simp only [Bool.false_eq_true, ↓reduceIte]
    have ho := Chain.toNat_le ER
    generalize ER.toNat = o' at *
    have e1 : 2 * K + o' + 2 - 3 - (2 * K + o' + 2 + 1 - 2 * x) = 2 * (x - 2) := by omega
    unfold posL
    rw [if_neg (by omega), if_neg (by omega), e1, if_pos (Nat.mul_mod_right 2 _),
      Nat.mul_div_cancel_left _ (by norm_num)]
    refine Prod.ext rfl ?_; dsimp only; omega
  · simp only [↓reduceIte] at hv'
    rw [node_iff (Nat.zero_le K)] at hv'; simp only [Bool.toNat_false] at hv'
    clear hv hN
    rw [hn]; unfold labL; simp only [↓reduceIte]
    split_ifs <;> simp only [posL] <;> (try split_ifs) <;>
      first | contradiction | (exfalso; omega) | (refine Prod.ext ?_ ?_ <;> dsimp only <;> first | rfl | omega)

lemma labR_lt (hK : 1 ≤ K) {v : Bool × ℕ} (hv : v.2 < (dDiv K EL false K).N)
    (hv' : if v.1 then ((dDiv K EL false K).ev v.2).node = true else HasPrev (dDiv K EL false K).ev v.2) :
    labR (nD K EL false) (EL.toNat + K) v < nD K EL false := by
  have hN := N_eq (le_refl K) (EL := EL) (ER := false)
  have h0 := Chain.toNat_le EL
  simp only [Bool.toNat_false] at hN
  obtain ⟨b, x⟩ := v
  simp only at hv
  unfold labR nD; simp only [Bool.toNat_false]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hv' ⊢
    rw [hasPrev_iff (le_refl K) hv] at hv'
    split_ifs <;> omega
  · simp only [↓reduceIte] at hv' ⊢
    rw [node_iff (le_refl K)] at hv'
    split_ifs <;> omega

lemma posR_labR (hK : 1 ≤ K) {v : Bool × ℕ} (hv : v.2 < (dDiv K EL false K).N)
    (hv' : if v.1 then ((dDiv K EL false K).ev v.2).node = true else HasPrev (dDiv K EL false K).ev v.2) :
    posR (nD K EL false) (EL.toNat + K) (labR (nD K EL false) (EL.toNat + K) v) = v := by
  have hN := N_eq (le_refl K) (EL := EL) (ER := false)
  have h0 := Chain.toNat_le EL
  simp only [Bool.toNat_false] at hN
  obtain ⟨b, x⟩ := v
  simp only at hv
  have hx2 : x < EL.toNat + K + 2 := by omega
  have hn : nD K EL false = 2 * K + EL.toNat + 2 := by unfold nD; simp
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hv'
    rw [hasPrev_iff (le_refl K) hv] at hv'
    clear hv hN
    rw [hn]; unfold labR; simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp only [posR] <;> (try split_ifs) <;>
      first | contradiction | (exfalso; omega) | (refine Prod.ext ?_ ?_ <;> dsimp only <;> first | rfl | omega)
  · simp only [↓reduceIte] at hv'
    rw [node_iff (le_refl K)] at hv'
    clear hv hN
    rw [hn]; unfold labR; simp only [↓reduceIte]
    split_ifs <;> simp only [posR] <;> (try split_ifs) <;>
      first | contradiction | (exfalso; omega) | (refine Prod.ext ?_ ?_ <;> dsimp only <;> first | rfl | omega)

variable (K ER) in
/-- The relabelling for the left-tails divide. -/
def equivL (hK : 1 ≤ K) : Fin (nD K false ER) ≃ (dDiv K false ER 0).V where
  toFun t := ⟨((posL (nD K false ER) t).1, ⟨(posL (nD K false ER) t).2, (posL_valid hK t.2).1⟩),
    (posL_valid hK t.2).2⟩
  invFun v := ⟨labL (nD K false ER) (v.1.1, v.1.2.1), labL_lt hK (v := (v.1.1, v.1.2.1)) v.1.2.2 v.2⟩
  left_inv t := Fin.ext (labL_posL (by unfold nD; simp; omega) t.2)
  right_inv v := by
    obtain ⟨⟨b, x, hx⟩, hv⟩ := v
    have h := posL_labL (ER := ER) hK (v := (b, x)) hx hv
    apply Subtype.ext
    simp only [h]

variable (K EL) in
/-- The relabelling for the right-tails divide. -/
def equivR (hK : 1 ≤ K) : Fin (nD K EL false) ≃ (dDiv K EL false K).V where
  toFun t := ⟨((posR (nD K EL false) (EL.toNat + K) t).1,
      ⟨(posR (nD K EL false) (EL.toNat + K) t).2, (posR_valid hK t.2).1⟩), (posR_valid hK t.2).2⟩
  invFun v := ⟨labR (nD K EL false) (EL.toNat + K) (v.1.1, v.1.2.1),
    labR_lt hK (v := (v.1.1, v.1.2.1)) v.1.2.2 v.2⟩
  left_inv t := Fin.ext (labR_posR (by have := Chain.toNat_le EL; unfold nD; simp; omega) (by omega) t.2)
  right_inv v := by
    obtain ⟨⟨b, x, hx⟩, hv⟩ := v
    have h := posR_labR (EL := EL) hK (v := (b, x)) hx hv
    apply Subtype.ext
    simp only [h]

/-- **Lemma D, left tails.** The line crossing the two free tails at the open left end: `-dtails n`. -/
theorem quiver_eq_tailsL (hK : 1 ≤ K) :
    (dDiv K false ER 0).quiver.submatrix (equivL K ER hK) (equivL K ER hK) = -dtails (nD K false ER) := by
  ext t t'
  simp only [Matrix.submatrix_apply, ScanDivide.quiver, scanQuiver, equivL, Equiv.coe_fn_mk, Matrix.neg_apply]
  rw [qv_eq_qvD (Nat.zero_le K) (posL_valid hK t.2).1 (posL_valid hK t.2).2 (posL_valid hK t'.2).1
    (posL_valid hK t'.2).2]
  have := qvD_posL (ER := ER) hK t.2 t'.2
  simp only [Bool.toNat_false, Nat.zero_add] at this ⊢
  rw [this]; rfl

/-- **Lemma D, right tails.** The line crossing the two free tails at the open right end: `dtails n`. -/
theorem quiver_eq_tailsR (hK : 1 ≤ K) :
    (dDiv K EL false K).quiver.submatrix (equivR K EL hK) (equivR K EL hK) = dtails (nD K EL false) := by
  ext t t'
  simp only [Matrix.submatrix_apply, ScanDivide.quiver, scanQuiver, equivR, Equiv.coe_fn_mk]
  rw [qv_eq_qvD (le_refl K) (posR_valid hK t.2).1 (posR_valid hK t.2).2 (posR_valid hK t'.2).1
    (posR_valid hK t'.2).2]
  exact qvD_posR hK t.2 t'.2

end DDiv



end QuiverMutation.FPSTConj
