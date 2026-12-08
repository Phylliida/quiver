import QuiverMutation.FPSTConj.Words

/-!
# The quiver of a scannable divide is the quiver of its plabic fence (corrected FPST Remark 12.3)

For the event word `ev 0, …, ev (N-1)` of a scannable divide, the *doubled fence word* `dbl ev M` has the letters
of event `x` at positions `2x, 2x+1`: a node at level `l` becomes `σ_l τ_l` (`l` odd) or `τ_l σ_l` (`l` even), a
cap at level `l` becomes `σ_l` followed by a *dummy* letter at the isolated level `M + 2x` (`M` larger than all
levels + 1), which takes part in no face. `phi_qequiv`: `Q(D) = Q(Φ₁(D))` up to the relabelling node `x ↦ 2x+1`,
region `(prv e, e) ↦ 2e`. (FPST Rem. 12.3 asserts this for the fence `Φ(D)` with all nodes `σ τ`; that is false
in general; the parity rule is needed.)
-/

namespace QuiverMutation.FPSTConj

/-- First letter of an event. -/
def firstL (a : Ev) : Ltr :=
  if a.node then (if a.lvl % 2 = 1 then ⟨true, a.lvl⟩ else ⟨false, a.lvl⟩) else ⟨true, a.lvl⟩

/-- Second letter of an event at position `x` (a dummy for caps). -/
def secondL (a : Ev) (x M : ℕ) : Ltr :=
  if a.node then (if a.lvl % 2 = 1 then ⟨false, a.lvl⟩ else ⟨true, a.lvl⟩) else ⟨true, M + 2 * x⟩

/-- The doubled fence word. -/
def dbl (ev : ℕ → Ev) (M : ℕ) (y : ℕ) : Ltr :=
  if y % 2 = 0 then firstL (ev (y / 2)) else secondL (ev (y / 2)) (y / 2) M

section phi

variable {ev : ℕ → Ev} {N M : ℕ}

lemma dbl_even (x : ℕ) : dbl ev M (2 * x) = firstL (ev x) := by
  simp [dbl]

lemma dbl_odd (x : ℕ) : dbl ev M (2 * x + 1) = secondL (ev x) x M := by
  have h1 : (2 * x + 1) / 2 = x := by omega
  simp only [dbl, if_neg (show ¬ (2 * x + 1) % 2 = 0 by omega), h1]

lemma firstL_lvl (a : Ev) : (firstL a).lvl = a.lvl := by unfold firstL; split_ifs <;> rfl

lemma secondL_lvl_node {a : Ev} (h : a.node = true) (x M : ℕ) : (secondL a x M).lvl = a.lvl := by
  unfold secondL; rw [if_pos h]; split_ifs <;> rfl

lemma secondL_lvl_cap {a : Ev} (h : a.node = false) (x M : ℕ) : (secondL a x M).lvl = M + 2 * x := by
  unfold secondL; rw [if_neg (by simp [h])]

lemma dbl_lvl (y : ℕ) : (dbl ev M y).lvl =
    if y % 2 = 1 ∧ (ev (y / 2)).node = false then M + 2 * (y / 2) else (ev (y / 2)).lvl := by
  unfold dbl
  by_cases h : y % 2 = 0
  · rw [if_pos h, if_neg (by omega), firstL_lvl]
  · rw [if_neg h]
    cases hn : (ev (y / 2)).node
    · rw [if_pos ⟨by omega, rfl⟩, secondL_lvl_cap hn]
    · rw [if_neg (by simp), secondL_lvl_node hn]

variable (hM : ∀ x < N, (ev x).lvl + 2 ≤ M)
include hM

/-- A non-dummy position has the level of its event; dummies are far above. -/
lemma dbl_lvl_real {y : ℕ} (hy : y < 2 * N) (hreal : ¬ (y % 2 = 1 ∧ (ev (y / 2)).node = false)) :
    (dbl ev M y).lvl = (ev (y / 2)).lvl := by
  rw [dbl_lvl, if_neg hreal]

lemma dbl_lvl_dummy {y : ℕ} (hd : y % 2 = 1 ∧ (ev (y / 2)).node = false) :
    (dbl ev M y).lvl = M + 2 * (y / 2) := by
  rw [dbl_lvl, if_pos hd]

/-- Two positions of `dbl` (below `2N`) at the same level, one of which is real, are both real, of events at the
same level. -/
lemma dbl_same_lvl {y z : ℕ} (hy : y < 2 * N) (hz : z < 2 * N)
    (hzr : ¬ (z % 2 = 1 ∧ (ev (z / 2)).node = false)) (h : (dbl ev M y).lvl = (dbl ev M z).lvl) :
    ¬ (y % 2 = 1 ∧ (ev (y / 2)).node = false) ∧ (ev (y / 2)).lvl = (ev (z / 2)).lvl := by
  rw [dbl_lvl_real hM hz hzr] at h
  have hz2 := hM (z / 2) (by omega)
  by_cases hyd : y % 2 = 1 ∧ (ev (y / 2)).node = false
  · rw [dbl_lvl_dummy hM hyd] at h; omega
  · rw [dbl_lvl_real hM hy hyd] at h; exact ⟨hyd, h⟩

lemma hasPrev_dbl_node {x : ℕ} (hx : x < N) (hn : (ev x).node = true) :
    HasPrev (wev (dbl ev M)) (2 * x + 1) ∧ prv (wev (dbl ev M)) (2 * x + 1) = 2 * x := by
  have hl : (wev (dbl ev M) (2 * x)).lvl = (wev (dbl ev M) (2 * x + 1)).lvl := by
    show (dbl ev M (2 * x)).lvl = (dbl ev M (2 * x + 1)).lvl
    rw [dbl_even, dbl_odd, firstL_lvl, secondL_lvl_node hn]
  exact ⟨⟨2 * x, by omega, hl⟩, prv_eq_of (by omega) hl (fun q h1 h2 => by omega)⟩

lemma not_hasPrev_dbl_cap {x : ℕ} (hx : x < N) (hn : (ev x).node = false) :
    ¬ HasPrev (wev (dbl ev M)) (2 * x + 1) := by
  rintro ⟨q, hq, hl⟩
  change (dbl ev M q).lvl = (dbl ev M (2 * x + 1)).lvl at hl
  rw [dbl_odd, secondL_lvl_cap hn] at hl
  by_cases hqd : q % 2 = 1 ∧ (ev (q / 2)).node = false
  · rw [dbl_lvl_dummy hM hqd] at hl; omega
  · rw [dbl_lvl_real hM (by omega) hqd] at hl; have := hM (q / 2) (by omega); omega

lemma hasPrev_dbl_even {e : ℕ} (he : e < N) :
    HasPrev (wev (dbl ev M)) (2 * e) ↔ HasPrev ev e := by
  have hre : ¬ ((2 * e) % 2 = 1 ∧ (ev (2 * e / 2)).node = false) := by omega
  constructor
  · rintro ⟨q, hq, hl⟩
    obtain ⟨hqr, hql⟩ := dbl_same_lvl hM (by omega) (by omega) hre hl
    rw [show 2 * e / 2 = e by omega] at hql
    exact ⟨q / 2, by omega, hql⟩
  · rintro ⟨p, hp, hl⟩
    refine ⟨2 * p, by omega, ?_⟩
    show (dbl ev M (2 * p)).lvl = (dbl ev M (2 * e)).lvl
    rw [dbl_even, dbl_even, firstL_lvl, firstL_lvl]; exact hl

lemma prv_dbl_even {e : ℕ} (he : e < N) (hp : HasPrev ev e) :
    prv (wev (dbl ev M)) (2 * e) = 2 * prv ev e + (if (ev (prv ev e)).node then 1 else 0) := by
  have h1 := prv_lt hp
  have h2 := prv_lvl hp
  have hre : ¬ ((2 * e) % 2 = 1 ∧ (ev (2 * e / 2)).node = false) := by omega
  apply prv_eq_of
  · split_ifs <;> omega
  · show (dbl ev M _).lvl = (dbl ev M (2 * e)).lvl
    rw [dbl_even, firstL_lvl]
    split_ifs with hn
    · rw [dbl_odd, secondL_lvl_node hn, h2]
    · rw [add_zero, dbl_even, firstL_lvl, h2]
  · intro q hq1 hq2 hl
    change (dbl ev M q).lvl = (dbl ev M (2 * e)).lvl at hl
    obtain ⟨hqr, hql⟩ := dbl_same_lvl hM (by omega) (by omega) hre hl
    rw [show 2 * e / 2 = e by omega] at hql
    have hx1 : prv ev e ≤ q / 2 := by split_ifs at hq1 <;> omega
    rcases Nat.eq_or_lt_of_le hx1 with hx | hx
    · -- q is a letter of the event `prv e`
      split_ifs at hq1 with hn
      · omega
      · apply hqr; constructor
        · omega
        · rw [← hx]; simpa using hn
    · exact prv_max hx (by omega) hql

omit hM in
lemma sgn_secondL {a : Ev} (h : a.node = true) (x : ℕ) :
    sgnLtr (secondL a x M) = if a.lvl % 2 = 1 then -1 else 1 := by
  unfold secondL sgnLtr; rw [if_pos h]; split_ifs <;> simp_all

omit hM in
lemma sgn_firstL {a : Ev} (h : a.node = true) : sgnLtr (firstL a) = if a.lvl % 2 = 1 then 1 else -1 := by
  unfold firstL sgnLtr; rw [if_pos h]; split_ifs <;> simp_all

omit hM in
lemma horL_node_top {a : Ev} (h : a.node = true) (x : ℕ) :
    horL (a.lvl + 1) (firstL a) (secondL a x M) = if a.lvl % 2 = 1 then 1 else -1 := by
  unfold firstL secondL horL WhiteL; rw [if_pos h, if_pos h]
  rcases Nat.mod_two_eq_zero_or_one a.lvl with h2 | h2 <;> simp [h2]

omit hM in
lemma horL_node_bot {a : Ev} (h : a.node = true) (x : ℕ) :
    horL a.lvl (firstL a) (secondL a x M) = if a.lvl % 2 = 1 then -1 else 1 := by
  unfold firstL secondL horL WhiteL; rw [if_pos h, if_pos h]
  rcases Nat.mod_two_eq_zero_or_one a.lvl with h2 | h2 <;> simp [h2]

set_option maxHeartbeats 1000000 in
/-- Node–region entries. -/
lemma fq_dbl_NR {x e : ℕ} (hx : x < N) (hxn : (ev x).node = true) (he : e < N) (hpe : HasPrev ev e) :
    fq (dbl ev M) (2 * x + 1) (2 * e) = qv ev (true, x) (false, e) := by
  have hp := prv_lt hpe
  have hlp := prv_lvl hpe
  rw [fq_eq_fqLoc, (hasPrev_dbl_node hM hx hxn).2, prv_dbl_even hM he hpe, dbl_even, dbl_odd, dbl_even]
  simp only [qv, NR, sgn]
  generalize dbl ev M (2 * prv ev e + if (ev (prv ev e)).node then 1 else 0) = B
  have hpx : prv ev e = x → (ev e).lvl = (ev x).lvl := fun h => by rw [← hlp, h]
  have hEl : (secondL (ev x) x M).lvl = (ev x).lvl := secondL_lvl_node hxn x M
  have hAl : (firstL (ev x)).lvl = (ev x).lvl := firstL_lvl _
  have hFl : (firstL (ev e)).lvl = (ev e).lvl := firstL_lvl _
  have hb : ∀ δ : ℕ, δ ≤ 1 → (2 * prv ev e + δ = 2 * x + 1 ↔ prv ev e = x ∧ δ = 1) := fun δ hδ => by omega
  have hδ : (if (ev (prv ev e)).node then 1 else 0) ≤ 1 := by split_ifs <;> omega
  generalize hd : (if (ev (prv ev e)).node then 1 else 0) = δ at *
  rcases lt_trichotomy (ev e).lvl (ev x).lvl with h | h | h
  · by_cases h3 : (ev x).lvl = (ev e).lvl + 1
    · rw [← neg_neg (fqLoc _ _ _ _ _ _ _ _), ← fqLoc_antisymm, fqLoc_up (by rw [hEl, hFl]; exact h3)]
      by_cases hov : max (2 * prv ev e + δ) (2 * x) < min (2 * e) (2 * x + 1)
      · have h1 : prv ev e < x := by
          simp only [max_lt_iff, lt_min_iff] at hov
          rcases Nat.lt_or_ge (prv ev e) x with h' | h'
          · exact h'
          · exfalso; have : prv ev e = x := by omega
            have := hpx this; omega
        have h2 : x < e := by simp only [max_lt_iff, lt_min_iff] at hov; omega
        rw [if_pos hov, if_neg (show ¬ 2 * x < 2 * prv ev e + δ by omega),
          if_neg (show ¬ 2 * e < 2 * x + 1 by omega), hEl, horL_node_bot hxn,
          if_pos (Or.inr ⟨Or.inr h3, h1, h2⟩)]
        rcases Nat.mod_two_eq_zero_or_one (ev x).lvl with hm | hm <;>
          simp [hm, show ¬ ((ev e).lvl % 2 = 0) ∨ (ev e).lvl % 2 = 0 from by omega] <;> omega
      · rw [if_neg hov, if_neg]
        · simp
        · rintro (⟨hl, -⟩ | ⟨-, h1, h2⟩)
          · omega
          · apply hov; simp only [max_lt_iff, lt_min_iff]; omega
    · rw [fqLoc_far (by rw [hEl, hFl]; omega), if_neg]
      rintro (⟨hl, -⟩ | ⟨hl, -⟩) <;> omega
  · -- same level
    unfold fqLoc
    rw [hEl, hFl, if_neg (show ¬ ((ev e).lvl = (ev x).lvl + 1 ∧ _) by omega),
      if_neg (show ¬ ((ev x).lvl = (ev e).lvl + 1 ∧ _) by omega)]
    by_cases hpx' : prv ev e = x
    · have hδ1 : δ = 1 := by
        rw [← hd, hpx', if_pos hxn]
      rw [if_pos ⟨h, (hb δ hδ).2 ⟨hpx', hδ1⟩⟩, if_neg (show ¬ ((ev x).lvl = (ev e).lvl ∧ 2 * x = 2 * e) by omega),
        sgn_secondL hxn, if_pos (Or.inl ⟨h, Or.inl hpx'⟩), h]
      rcases Nat.mod_two_eq_zero_or_one (ev x).lvl with hm | hm <;> simp [hm]
    · rw [if_neg (show ¬ ((ev e).lvl = (ev x).lvl ∧ 2 * prv ev e + δ = 2 * x + 1) by
        rintro ⟨-, h'⟩; exact hpx' ((hb δ hδ).1 h').1)]
      by_cases hxe : x = e
      · subst hxe
        rw [if_pos ⟨rfl, rfl⟩, sgn_firstL hxn, if_pos (Or.inl ⟨rfl, Or.inr rfl⟩)]
        rcases Nat.mod_two_eq_zero_or_one (ev x).lvl with hm | hm <;> simp [hm]
      · rw [if_neg (show ¬ ((ev x).lvl = (ev e).lvl ∧ 2 * x = 2 * e) by omega), if_neg]
        · simp
        · rintro (⟨-, h1 | h1⟩ | ⟨hl, -⟩)
          · exact hpx' h1
          · exact hxe h1.symm
          · omega
  · by_cases h3 : (ev e).lvl = (ev x).lvl + 1
    · rw [fqLoc_up (by rw [hEl, hFl]; exact h3)]
      by_cases hov : max (2 * x) (2 * prv ev e + δ) < min (2 * x + 1) (2 * e)
      · have h1 : prv ev e < x := by
          simp only [max_lt_iff, lt_min_iff] at hov
          rcases Nat.lt_or_ge (prv ev e) x with h' | h'
          · exact h'
          · exfalso; have : prv ev e = x := by omega
            have := hpx this; omega
        have h2 : x < e := by simp only [max_lt_iff, lt_min_iff] at hov; omega
        rw [if_pos hov, if_pos (show 2 * prv ev e + δ < 2 * x by omega), if_pos (show 2 * x + 1 < 2 * e by omega),
          hFl, h3, horL_node_top hxn, if_pos (Or.inr ⟨Or.inl rfl, h1, h2⟩)]
        rcases Nat.mod_two_eq_zero_or_one (ev x).lvl with hm | hm <;>
          simp [hm, show ((ev x).lvl + 1) % 2 = 1 - (ev x).lvl % 2 by omega]
      · rw [if_neg hov, if_neg]
        rintro (⟨hl, -⟩ | ⟨-, h1, h2⟩)
        · omega
        · apply hov; simp only [max_lt_iff, lt_min_iff]; omega
    · rw [fqLoc_far (by rw [hEl, hFl]; omega), if_neg]
      rintro (⟨hl, -⟩ | ⟨hl, -⟩) <;> omega

/-- Node–node entries vanish. -/
lemma fq_dbl_NN {x y : ℕ} (hx : x < N) (hxn : (ev x).node = true) (hy : y < N) (hyn : (ev y).node = true) :
    fq (dbl ev M) (2 * x + 1) (2 * y + 1) = 0 := by
  by_cases hxy : x = y
  · subst hxy; exact fq_self _ _
  · rw [fq_eq_fqLoc, (hasPrev_dbl_node hM hx hxn).2, (hasPrev_dbl_node hM hy hyn).2]
    unfold fqLoc
    rw [if_neg (show ¬ (_ ∧ 2 * y = 2 * x + 1) by omega), if_neg (show ¬ (_ ∧ 2 * x = 2 * y + 1) by omega),
      if_neg (show ¬ (_ ∧ max (2 * x) (2 * y) < min (2 * x + 1) (2 * y + 1)) by
        simp only [max_lt_iff, lt_min_iff]; omega),
      if_neg (show ¬ (_ ∧ max (2 * y) (2 * x) < min (2 * y + 1) (2 * x + 1)) by
        simp only [max_lt_iff, lt_min_iff]; omega)]
    ring

end phi

/-- The shape of the event word of a scannable divide (FPST Def. 11.1): `nL` left caps at pairwise non-adjacent
levels, then nodes, then `nR` right caps at pairwise non-adjacent levels. -/
structure Shape (ev : ℕ → Ev) (N nL nR : ℕ) : Prop where
  le : nL + nR ≤ N
  cap_iff : ∀ x < N, (ev x).node = false ↔ (x < nL ∨ N - nR ≤ x)
  left : ∀ x y, x < y → y < nL → (ev x).lvl + 2 ≤ (ev y).lvl ∨ (ev y).lvl + 2 ≤ (ev x).lvl
  right : ∀ x y, N - nR ≤ x → x < y → y < N → (ev x).lvl + 2 ≤ (ev y).lvl ∨ (ev y).lvl + 2 ≤ (ev x).lvl

namespace Shape

variable {ev : ℕ → Ev} {N nL nR : ℕ} (S : Shape ev N nL nR)
include S

/-- A cap followed by an event at its level is a left cap. -/
lemma left_of_next {x y : ℕ} (hxn : (ev x).node = false) (hxy : x < y) (hy : y < N)
    (hl : (ev y).lvl = (ev x).lvl) : x < nL := by
  rcases (S.cap_iff x (by omega)).1 hxn with h | h
  · exact h
  · have := S.right x y h hxy hy; omega

/-- A cap with an earlier event at its level is a right cap. -/
lemma right_of_prev {x : ℕ} (hx : x < N) (hxn : (ev x).node = false) (hp : HasPrev ev x) : N - nR ≤ x := by
  rcases (S.cap_iff x hx).1 hxn with h | h
  · obtain ⟨q, hq, hl⟩ := hp; have := S.left q x hq h; omega
  · exact h

end Shape

section phi2

variable {ev : ℕ → Ev} {N M nL nR : ℕ}

lemma dbl_last (x : ℕ) :
    dbl ev M (2 * x + (if (ev x).node then 1 else 0)) =
      if (ev x).node then secondL (ev x) x M else firstL (ev x) := by
  split_ifs with h
  · exact dbl_odd x
  · simpa using dbl_even x

lemma white_secondL_top {a : Ev} (h : a.node = true) (x : ℕ) :
    WhiteL (a.lvl + 1) (secondL a x M) ↔ a.lvl % 2 = 0 := by
  unfold secondL WhiteL; rw [if_pos h]
  rcases Nat.mod_two_eq_zero_or_one a.lvl with h2 | h2 <;> simp [h2]

lemma white_secondL_bot {a : Ev} (h : a.node = true) (x : ℕ) :
    WhiteL a.lvl (secondL a x M) ↔ a.lvl % 2 = 1 := by
  unfold secondL WhiteL; rw [if_pos h]
  rcases Nat.mod_two_eq_zero_or_one a.lvl with h2 | h2 <;> simp [h2]

lemma white_firstL_top {a : Ev} (h : a.node = true) : WhiteL (a.lvl + 1) (firstL a) ↔ a.lvl % 2 = 1 := by
  unfold firstL WhiteL; rw [if_pos h]
  rcases Nat.mod_two_eq_zero_or_one a.lvl with h2 | h2 <;> simp [h2]

lemma white_firstL_bot {a : Ev} (h : a.node = true) : WhiteL a.lvl (firstL a) ↔ a.lvl % 2 = 0 := by
  unfold firstL WhiteL; rw [if_pos h]
  rcases Nat.mod_two_eq_zero_or_one a.lvl with h2 | h2 <;> simp [h2]

set_option maxHeartbeats 1000000 in
/-- Region–region entries, the second region one level up. -/
lemma fq_dbl_RR_up (S : Shape ev N nL nR) (hM : ∀ x < N, (ev x).lvl + 2 ≤ M) {e f : ℕ} (he : e < N)
    (hf : f < N) (hpe : HasPrev ev e) (hpf : HasPrev ev f) (hl : (ev f).lvl = (ev e).lvl + 1) :
    fq (dbl ev M) (2 * e) (2 * f) = if max (prv ev e) (prv ev f) < min e f then sgn (ev e).lvl else 0 := by
  have hp := prv_lt hpe
  have hq := prv_lt hpf
  have hlp := prv_lvl hpe
  have hlq := prv_lvl hpf
  rw [fq_eq_fqLoc, prv_dbl_even hM he hpe, prv_dbl_even hM hf hpf, dbl_even, dbl_even, dbl_last, dbl_last,
    fqLoc_up (by rw [firstL_lvl, firstL_lvl]; exact hl)]
  generalize hP : prv ev e = p at *
  generalize hQ : prv ev f = q at *
  have hpf' : p ≠ f := fun h => by subst h; omega
  have hqe : q ≠ e := fun h => by subst h; omega
  have hpq : p ≠ q := fun h => by subst h; omega
  have hδ : ∀ δ : ℕ, δ ≤ 1 → ∀ ε : ℕ, ε ≤ 1 →
      (max (2 * p + δ) (2 * q + ε) < min (2 * e) (2 * f) ↔ max p q < min e f) := by
    intro δ hδ ε hε; simp only [max_lt_iff, lt_min_iff]; omega
  have hd1 : (if (ev p).node then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have hd2 : (if (ev q).node then 1 else 0) ≤ 1 := by split_ifs <;> omega
  rw [firstL_lvl]
  by_cases hov : max p q < min e f
  · rw [if_pos ((hδ _ hd1 _ hd2).2 hov), if_pos hov]
    simp only [max_lt_iff, lt_min_iff] at hov
    have hqp : (2 * q + (if (ev q).node then 1 else 0) < 2 * p + (if (ev p).node then 1 else 0)) ↔ q < p := by
      split_ifs <;> omega
    have hef : 2 * e < 2 * f ↔ e < f := by omega
    rw [if_congr hqp rfl rfl, if_congr hef rfl rfl]
    -- whiteness of the two endpoints
    have hWM : WhiteL (ev f).lvl (if q < p then (if (ev p).node then secondL (ev p) p M else firstL (ev p))
        else (if (ev q).node then secondL (ev q) q M else firstL (ev q))) ↔ (ev e).lvl % 2 = 0 := by
      by_cases hqp' : q < p
      · rw [if_pos hqp']
        cases hnp : (ev p).node
        · exfalso
          have h1 := S.left_of_next hnp hov.1.1 he hlp.symm
          have := S.left q p hqp' h1; omega
        · rw [if_pos rfl, hl, ← hlp]; exact white_secondL_top hnp p
      · rw [if_neg hqp']
        cases hnq : (ev q).node
        · exfalso
          have h1 := S.left_of_next hnq hov.2.2 hf hlq.symm
          have := S.left p q (by omega) h1; omega
        · rw [if_pos rfl, ← hlq, white_secondL_bot hnq q]; omega
    have hWm : WhiteL (ev f).lvl (if e < f then firstL (ev e) else firstL (ev f)) ↔ (ev e).lvl % 2 = 1 := by
      by_cases hef' : e < f
      · rw [if_pos hef']
        cases hne : (ev e).node
        · exfalso
          have h1 := S.right_of_prev he hne hpe
          have := S.right e f h1 hef' hf; omega
        · rw [hl]; exact white_firstL_top hne
      · rw [if_neg hef']
        have hne' : e ≠ f := fun h => by subst h; omega
        have hfe : f < e := by omega
        cases hnf : (ev f).node
        · exfalso
          have h1 := S.right_of_prev hf hnf hpf
          have := S.right f e h1 hfe he; omega
        · rw [white_firstL_bot hnf]; omega
    unfold horL sgn
    rcases Nat.mod_two_eq_zero_or_one (ev e).lvl with hm | hm
    · rw [if_pos ⟨hWM.2 hm, fun h => by have := hWm.1 h; omega⟩, if_pos hm]
    · rw [if_neg (fun h => by have := hWM.1 h.1; omega), if_pos ⟨fun h => by have := hWM.1 h; omega, hWm.2 hm⟩,
        if_neg (by omega)]
  · rw [if_neg (fun h => hov ((hδ _ hd1 _ hd2).1 h)), if_neg hov]

set_option maxHeartbeats 1000000 in
/-- Region–region entries. -/
lemma fq_dbl_RR (S : Shape ev N nL nR) (hM : ∀ x < N, (ev x).lvl + 2 ≤ M) {e f : ℕ} (he : e < N)
    (hf : f < N) (hpe : HasPrev ev e) (hpf : HasPrev ev f) :
    fq (dbl ev M) (2 * e) (2 * f) = qv ev (false, e) (false, f) := by
  simp only [qv, RR]
  rcases lt_trichotomy (ev e).lvl (ev f).lvl with h | h | h
  · by_cases h1 : (ev f).lvl = (ev e).lvl + 1
    · rw [fq_dbl_RR_up S hM he hf hpe hpf h1, if_neg (show ¬ ((ev e).lvl = (ev f).lvl + 1 ∧ _) by omega)]
      by_cases hov : max (prv ev e) (prv ev f) < min e f
      · rw [if_pos hov, if_pos ⟨h1, hov⟩]; ring
      · rw [if_neg hov, if_neg (fun h' => hov h'.2)]; ring
    · rw [fq_eq_fqLoc, prv_dbl_even hM he hpe, prv_dbl_even hM hf hpf, dbl_even, dbl_even,
        fqLoc_far (by rw [firstL_lvl, firstL_lvl]; omega),
        if_neg (show ¬ ((ev f).lvl = (ev e).lvl + 1 ∧ _) by omega),
        if_neg (show ¬ ((ev e).lvl = (ev f).lvl + 1 ∧ _) by omega)]
      ring
  · -- same level: no shared edge (validity excludes a cap in the middle of its level)
    have hp := prv_lt hpe
    have hq := prv_lt hpf
    have hlp := prv_lvl hpe
    have hlq := prv_lvl hpf
    rw [fq_eq_fqLoc, prv_dbl_even hM he hpe, prv_dbl_even hM hf hpf, dbl_even, dbl_even]
    unfold fqLoc
    rw [firstL_lvl, firstL_lvl, if_neg (show ¬ ((ev f).lvl = (ev e).lvl + 1 ∧ _) by omega),
      if_neg (show ¬ ((ev e).lvl = (ev f).lvl + 1 ∧ _) by omega),
      if_neg (show ¬ ((ev f).lvl = (ev e).lvl + 1 ∧ _) by omega),
      if_neg (show ¬ ((ev e).lvl = (ev f).lvl + 1 ∧ _) by omega)]
    have k1 : ¬ (2 * prv ev f + (if (ev (prv ev f)).node then 1 else 0) = 2 * e) := by
      intro hc
      have hqe : prv ev f = e := by split_ifs at hc <;> omega
      have hcap : (ev e).node = false := by
        rw [← hqe]; by_contra hn; simp only [Bool.not_eq_false] at hn; rw [if_pos hn] at hc; omega
      have h1 := S.right_of_prev he hcap hpe
      have h2 := S.left_of_next hcap (show e < f by omega) hf (by rw [← hqe]; exact hlq.symm ▸ rfl)
      have := S.le; omega
    have k2 : ¬ (2 * prv ev e + (if (ev (prv ev e)).node then 1 else 0) = 2 * f) := by
      intro hc
      have hpf' : prv ev e = f := by split_ifs at hc <;> omega
      have hcap : (ev f).node = false := by
        rw [← hpf']; by_contra hn; simp only [Bool.not_eq_false] at hn; rw [if_pos hn] at hc; omega
      have h1 := S.right_of_prev hf hcap hpf
      have h2 := S.left_of_next hcap (show f < e by omega) he (by rw [← hpf']; exact hlp.symm ▸ rfl)
      have := S.le; omega
    rw [if_neg (fun h' => k1 h'.2), if_neg (fun h' => k2 h'.2)]
    ring
  · by_cases h1 : (ev e).lvl = (ev f).lvl + 1
    · rw [fq_antisymm, fq_dbl_RR_up S hM hf he hpf hpe h1, if_neg (show ¬ ((ev f).lvl = (ev e).lvl + 1 ∧ _) by omega)]
      by_cases hov : max (prv ev f) (prv ev e) < min f e
      · rw [if_pos hov, if_pos ⟨h1, hov⟩]; ring
      · rw [if_neg hov, if_neg (fun h' => hov h'.2)]; ring
    · rw [fq_eq_fqLoc, prv_dbl_even hM he hpe, prv_dbl_even hM hf hpf, dbl_even, dbl_even,
        fqLoc_far (by rw [firstL_lvl, firstL_lvl]; omega),
        if_neg (show ¬ ((ev f).lvl = (ev e).lvl + 1 ∧ _) by omega),
        if_neg (show ¬ ((ev e).lvl = (ev f).lvl + 1 ∧ _) by omega)]
      ring

/-- Position of the face of `Φ₁(D)` corresponding to a vertex of `Q(D)`. -/
def phiPos (v : Bool × ℕ) : ℕ := if v.1 then 2 * v.2 + 1 else 2 * v.2

variable (ev N M) in
/-- The bijection between the vertices of `Q(D)` and the internal faces of the doubled fence. -/
def phiEquiv (hM : ∀ x < N, (ev x).lvl + 2 ≤ M) : SV ev N ≃ Face (dbl ev M) (2 * N) where
  toFun v := ⟨⟨phiPos (v.1.1, v.1.2.1), by unfold phiPos; split_ifs <;> omega⟩, by
    obtain ⟨⟨b, x, hx⟩, hv⟩ := v
    cases b
    · simp only [IsVert, Bool.false_eq_true, ↓reduceIte] at hv
      simp only [phiPos, Bool.false_eq_true, ↓reduceIte]
      exact (hasPrev_dbl_even hM hx).2 hv
    · simp only [IsVert, ↓reduceIte] at hv
      simp only [phiPos, ↓reduceIte]
      exact (hasPrev_dbl_node hM hx hv).1⟩
  invFun y := ⟨(decide (y.1.1 % 2 = 1), ⟨y.1.1 / 2, by omega⟩), by
    obtain ⟨⟨y, hy⟩, hp⟩ := y
    simp only
    by_cases hodd : y % 2 = 1
    · simp only [IsVert, hodd, decide_true, ↓reduceIte]
      by_contra hn
      simp only [Bool.not_eq_true] at hn
      apply not_hasPrev_dbl_cap hM (show y / 2 < N by omega) hn
      rwa [show 2 * (y / 2) + 1 = y by omega]
    · simp only [IsVert, hodd, decide_false, Bool.false_eq_true, ↓reduceIte]
      apply (hasPrev_dbl_even hM (show y / 2 < N by omega)).1
      rwa [show 2 * (y / 2) = y by omega]⟩
  left_inv v := by
    obtain ⟨⟨b, x, hx⟩, hv⟩ := v
    apply Subtype.ext
    cases b <;> simp [phiPos] <;> omega
  right_inv y := by
    obtain ⟨⟨y, hy⟩, hp⟩ := y
    apply Subtype.ext; apply Fin.ext
    simp only [phiPos]
    by_cases hodd : y % 2 = 1
    · simp [hodd]; omega
    · simp [hodd]; omega

/-- **Corrected FPST Remark 12.3.** The quiver `Q(D)` of a scannable divide (FPST Def. 4.2) is the quiver of its
plabic fence `Φ₁(D)` (nodes at odd levels `σ τ`, at even levels `τ σ`; caps `σ`), here in the doubled form with
isolated dummy letters. -/
theorem phi_qequiv (S : Shape ev N nL nR) (hM : ∀ x < N, (ev x).lvl + 2 ≤ M) :
    QEquiv (scanQuiver ev N) (fenceQuiver (dbl ev M) (2 * N)) := by
  refine QEquiv.of_eq_submatrix (phiEquiv ev N M hM) ?_
  ext ⟨⟨b, x, hx⟩, hv⟩ ⟨⟨c, y, hy⟩, hw⟩
  simp only [Matrix.submatrix_apply, scanQuiver, fenceQuiver, phiEquiv, Equiv.coe_fn_mk, phiPos]
  cases b <;> cases c <;> simp only [IsVert, Bool.false_eq_true, ↓reduceIte] at hv hw ⊢
  · exact (fq_dbl_RR S hM hx hy hv hw).symm
  · rw [fq_antisymm, fq_dbl_NR hM hy hw hx hv]; simp only [qv]; split_ifs <;> ring
  · exact (fq_dbl_NR hM hx hv hy hw).symm
  · rw [fq_dbl_NN hM hx hv hy hw]; rfl

end phi2

end QuiverMutation.FPSTConj
