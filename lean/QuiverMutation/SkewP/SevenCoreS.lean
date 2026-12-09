import QuiverMutation.SkewP.SeedOrderS
import QuiverMutation.SevenCycles

/-!
# Seven's matrix and one mutation, skew-symmetrizable (SKEWP, M3)

Symmetrizable version of the section `Seven` of `SevenCycles.lean`. Let `IsSymz d Q₀`, `Q₀` upper labelled, and
`t = seedOf Q₀ ks`.

* `BT d Q₀ ks = D B^t` (`Om d B^t`): skew-symmetric, with the sign pattern of `B^t`. The chordless-cycle argument
  only sees signs, so it is run on `BT` (`SevenS.lean`).
* `aTS d Q₀ ks v w = (c_v, c_w)` in the `symz d Q₀ = D A₀` form (Seven's quasi-Cartan companion
  `Cᵀ (D A₀) C`). Then `a_vv = 2 d_v` (`aTS_self`) and, in a seed order `σ`, `a_vw = -d_v b_vw` if `v` precedes `w`
  and `d_v b_vw` otherwise (`aTS_order`), so `|a_vw| = |d_v b_vw|` and the sign of `a` on an arrow records whether
  it points backwards. The red/green rule: `a_vw > 0` on an arrow `v → w` forces `v` red and `w` green.
* One mutation (`aTS_mutate`: `a'_pq = a_pq + m_q a_pk + m_p a_kq + 2 d_k m_p m_q`) and Seven's local moves with
  signs: `reduce_coreS`, `triangle_coreS`, `source_coreS`, `edge_unchangedS`.

All statements with `hST` are staged on `STAllS` (`IgusaS.lean`).
-/

namespace QuiverMutation.SkewP

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew

variable {n : ℕ} {d : Fin n → ℤ} {Q0 : Mat n}

/-- `D B^t`: skew-symmetric with the sign pattern of `B^t`. -/
def BT (d : Fin n → ℤ) (Q0 : Mat n) (ks : List (Fin n)) : Mat n := Om d (seedOf Q0 ks).B

lemma BT_apply (ks : List (Fin n)) (x y : Fin n) : BT d Q0 ks x y = d x * (seedOf Q0 ks).B x y := rfl

/-- Seven's quasi-Cartan companion in symmetrized form: `a_vw = (c_v, c_w)`. -/
def aTS (d : Fin n → ℤ) (Q0 : Mat n) (ks : List (Fin n)) (v w : Fin n) : ℤ :=
  bil (symz d Q0) ((seedOf Q0 ks).cvec v) ((seedOf Q0 ks).cvec w)

lemma seedB_symz (h : IsSymz d Q0) (ks : List (Fin n)) : IsSymz d (seedOf Q0 ks).B := by
  rw [seedOf_B]; exact h.mutateSeq ks

lemma BT_skew (h : IsSymz d Q0) (ks : List (Fin n)) : IsSkew (BT d Q0 ks) := (seedB_symz h ks).skew

lemma aTS_symm (h : IsSymz d Q0) (ks : List (Fin n)) (v w : Fin n) : aTS d Q0 ks v w = aTS d Q0 ks w v :=
  bil_symz_comm h _ _

lemma BT_pos_iff (h : IsSymz d Q0) (ks : List (Fin n)) (x y : Fin n) :
    0 < BT d Q0 ks x y ↔ 0 < (seedOf Q0 ks).B x y := by
  have := h.pos x; rw [BT_apply]; constructor <;> intro hh <;> nlinarith

lemma BT_neg_iff (h : IsSymz d Q0) (ks : List (Fin n)) (x y : Fin n) :
    BT d Q0 ks x y < 0 ↔ (seedOf Q0 ks).B x y < 0 := by
  have := h.pos x; rw [BT_apply]; constructor <;> intro hh <;> nlinarith

lemma BT_zero_iff (h : IsSymz d Q0) (ks : List (Fin n)) (x y : Fin n) :
    BT d Q0 ks x y = 0 ↔ (seedOf Q0 ks).B x y = 0 := by
  have := h.pos x; rw [BT_apply]; constructor <;> intro hh
  · rcases mul_eq_zero.1 hh with h1 | h1
    · omega
    · exact h1
  · rw [hh, mul_zero]

lemma ne_of_BT_pos (h : IsSymz d Q0) {ks : List (Fin n)} {v w : Fin n} (hp : 0 < BT d Q0 ks v w) : v ≠ w := by
  rintro rfl; have := BT_skew h ks v v; omega

lemma seedB_mutateS (ks : List (Fin n)) (k : Fin n) :
    (seedOf Q0 (ks ++ [k])).B = mutate k (seedOf Q0 ks).B := by
  rw [seedOf_append_singleton]; rfl

lemma BT_mutate_row (ks : List (Fin n)) (k x : Fin n) : BT d Q0 (ks ++ [k]) k x = -BT d Q0 ks k x := by
  rw [BT_apply, BT_apply, seedB_mutateS]; simp [mutate]

lemma BT_mutate_col (ks : List (Fin n)) (k x : Fin n) : BT d Q0 (ks ++ [k]) x k = -BT d Q0 ks x k := by
  rw [BT_apply, BT_apply, seedB_mutateS]; simp [mutate]

/-- Mutating at a common source `k` of `i` and `j` keeps `b_ij`. -/
lemma BT_mutate_srcpair (h : IsSymz d Q0) (ks : List (Fin n)) {k i j : Fin n} (hik : i ≠ k) (hjk : j ≠ k)
    (hki : 0 < BT d Q0 ks k i) (hkj : 0 < BT d Q0 ks k j) : BT d Q0 (ks ++ [k]) i j = BT d Q0 ks i j := by
  have hBskew := BT_skew h ks
  have hik' : (seedOf Q0 ks).B i k < 0 := (BT_neg_iff h ks i k).1 (by rw [hBskew]; linarith)
  have hkj' : 0 < (seedOf Q0 ks).B k j := (BT_pos_iff h ks k j).1 hkj
  rw [BT_apply, BT_apply, seedB_mutateS]
  simp only [mutate, hik, hjk, or_self, if_false]
  rw [show pos ((seedOf Q0 ks).B i k) = 0 from max_eq_right hik'.le,
    show pos (-(seedOf Q0 ks).B k j) = 0 from max_eq_right (by linarith)]
  ring

section Seven

variable (hST : STAllS) (h : IsSymz d Q0) (hup : UpperLabelled Q0)
include hST h hup

lemma cvec_roots (ks : List (Fin n)) : ∀ a, IsRealRoot (cartan Q0) ((seedOf Q0 ks).cvec a) :=
  ((hST n d Q0 h hup (seedOf Q0 ks).cvec).1 ⟨ks, 1, fun _ => rfl⟩).1

lemma aTS_self (ks : List (Fin n)) (v : Fin n) : aTS d Q0 ks v v = 2 * d v := by
  unfold aTS; rw [realRoot_bil_self h (cvec_roots hST h hup ks v), cvec_rootLen_st hST h hup ks v]

/-- **Seed orders and the red/green rule**, skew-symmetrizable. -/
theorem aTS_order (ks : List (Fin n)) : ∃ σ : Equiv.Perm (Fin n),
    (∀ a b, bil (companionS d Q0) ((seedOf Q0 ks).cvec (σ a)) ((seedOf Q0 ks).cvec (σ b)) =
      companionAtS d (seedOf Q0 ks).B σ a b) ∧
    (∀ v w, v ≠ w → aTS d Q0 ks v w =
      if opos σ v < opos σ w then -BT d Q0 ks v w else BT d Q0 ks v w) ∧
    (∀ v w, 0 < BT d Q0 ks v w → 0 < aTS d Q0 ks v w →
      ¬ Nonneg ((seedOf Q0 ks).cvec v) ∧ Nonneg ((seedOf Q0 ks).cvec w)) := by
  obtain ⟨σ, hgram, hst, -, -, -⟩ := seedOrderS_st hST h hup ks
  set B := (seedOf Q0 ks).B with hBdef
  set c := (seedOf Q0 ks).cvec with hcdef
  have hBs : IsSymz d B := seedB_symz h ks
  have hsplit : ∀ v w, aTS d Q0 ks v w =
      bil (companionS d Q0) (c v) (c w) + bil (companionS d Q0) (c w) (c v) :=
    fun v w => bil_symz_eq_companionS h hup _ _
  have key : ∀ v w, v ≠ w → aTS d Q0 ks v w =
      if opos σ v < opos σ w then -BT d Q0 ks v w else BT d Q0 ks v w := by
    intro v w hvw
    have hab : σ.symm v ≠ σ.symm w := fun h => hvw (σ.symm.injective h)
    rw [hsplit, ← Equiv.apply_symm_apply σ v, ← Equiv.apply_symm_apply σ w, hgram, hgram]
    simp only [companionAtS, companionS, relabel_apply, Function.comp_apply, opos,
      Equiv.apply_symm_apply, if_neg hab, if_neg (Ne.symm hab), BT_apply]
    rcases lt_or_gt_of_ne hab with hh | hh
    · rw [if_pos hh, if_neg (not_lt.2 hh.le), if_pos (Fin.lt_def.1 hh)]; ring
    · rw [if_neg (not_lt.2 hh.le), if_pos hh, if_neg (not_lt.2 (Fin.le_def.1 hh.le)), hBs.2 v w]; ring
  refine ⟨σ, hgram, key, fun v w hB hpos => ?_⟩
  have hvw : v ≠ w := ne_of_BT_pos h hB
  rw [key v w hvw] at hpos
  split_ifs at hpos with hlt
  · linarith
  have hab : σ.symm w < σ.symm v := by
    have hne : σ.symm w ≠ σ.symm v := fun h => hvw (σ.symm.injective h).symm
    simp only [opos] at hlt
    exact lt_of_le_of_ne (Fin.le_def.2 (not_lt.1 hlt)) hne
  obtain ⟨h1, h2⟩ := hst _ _ hab
  have hU : companionAtS d B σ (σ.symm w) (σ.symm v) = BT d Q0 ks v w := by
    simp only [companionAtS, companionS, relabel_apply, Function.comp_apply, Equiv.apply_symm_apply,
      if_neg hab.ne, if_pos hab, BT_apply]
    rw [hBs.2 v w]
  rw [hU] at h1 h2
  simp only [Equiv.apply_symm_apply] at h1 h2
  by_cases hw : Nonneg (c w) <;> by_cases hv : Nonneg (c v)
  · exact absurd (h1 (by simp [hw, hv])) (not_le.2 hB)
  · exact ⟨hv, hw⟩
  · exact absurd (h2 (by simp [hw]) (by simp [hv])) hB.ne'
  · exact absurd (h1 (by simp [hw, hv])) (not_le.2 hB)

lemma aTS_zero (ks : List (Fin n)) {v w : Fin n} (hvw : v ≠ w) (h0 : BT d Q0 ks v w = 0) :
    aTS d Q0 ks v w = 0 := by
  obtain ⟨σ, -, key, -⟩ := aTS_order hST h hup ks
  rw [key v w hvw, h0]; simp

lemma aTS_abs (ks : List (Fin n)) {v w : Fin n} (hvw : v ≠ w) :
    |aTS d Q0 ks v w| = |BT d Q0 ks v w| := by
  obtain ⟨σ, -, key, -⟩ := aTS_order hST h hup ks
  rw [key v w hvw]; split_ifs <;> simp [abs_neg]

/-- A green vertex has `a < 0` on its outgoing arrows. -/
lemma green_outS (ks : List (Fin n)) {k w : Fin n} (hg : Nonneg ((seedOf Q0 ks).cvec k))
    (hB : 0 < BT d Q0 ks k w) : aTS d Q0 ks k w < 0 := by
  obtain ⟨σ, -, -, hrg⟩ := aTS_order hST h hup ks
  have hne : aTS d Q0 ks k w ≠ 0 := fun h0 => by
    have h1 := aTS_abs hST h hup ks (ne_of_BT_pos h hB)
    rw [h0, abs_zero] at h1; have := abs_pos.2 hB.ne'; linarith
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact h'
  · exact absurd hg (hrg k w hB h').1

/-- A red vertex has `a < 0` on its incoming arrows. -/
lemma red_inS (ks : List (Fin n)) {u k : Fin n} (hr : ¬ Nonneg ((seedOf Q0 ks).cvec k))
    (hB : 0 < BT d Q0 ks u k) : aTS d Q0 ks u k < 0 := by
  obtain ⟨σ, -, -, hrg⟩ := aTS_order hST h hup ks
  have hne : aTS d Q0 ks u k ≠ 0 := fun h0 => by
    have h1 := aTS_abs hST h hup ks (ne_of_BT_pos h hB)
    rw [h0, abs_zero] at h1; have := abs_pos.2 hB.ne'; linarith
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact h'
  · exact absurd (hrg u k hB h').2 hr

/-! ### One mutation -/

lemma aTS_mutate (ks : List (Fin n)) (k : Fin n) {p q : Fin n} (hp : p ≠ k) (hq : q ≠ k) :
    aTS d Q0 (ks ++ [k]) p q = aTS d Q0 ks p q + mcoef (seedOf Q0 ks) k q * aTS d Q0 ks p k +
      mcoef (seedOf Q0 ks) k p * aTS d Q0 ks k q +
        mcoef (seedOf Q0 ks) k p * mcoef (seedOf Q0 ks) k q * (2 * d k) := by
  have hsc := realRootS_sign h (cvec_roots hST h hup ks k)
  have hkk := aTS_self hST h hup ks k
  have hsym := aTS_symm h ks k p
  unfold aTS at hkk hsym ⊢
  rw [seedOf_append_singleton, cvec_mutate _ _ hsc hp, cvec_mutate _ _ hsc hq]
  simp only [bil_add_left', bil_add_right', bil_smul_left', bil_smul_right']
  rw [hkk, ← hsym]
  ring

lemma aTS_mutate_k (ks : List (Fin n)) (k : Fin n) {q : Fin n} (hq : q ≠ k) :
    aTS d Q0 (ks ++ [k]) k q = -(aTS d Q0 ks k q + mcoef (seedOf Q0 ks) k q * (2 * d k)) := by
  have hsc := realRootS_sign h (cvec_roots hST h hup ks k)
  have hkk := aTS_self hST h hup ks k
  unfold aTS at hkk ⊢
  rw [seedOf_append_singleton, cvec_mutate _ _ hsc hq, cvec_mutate_k']
  simp only [bil_add_right', bil_smul_right', bil_neg_left']
  rw [hkk]
  ring

/-- Pairs with an endpoint not joined to `k` keep `b` and `a`. -/
lemma edge_unchangedS (ks : List (Fin n)) (k : Fin n) {x y : Fin n} (hx : x ≠ k) (hy : y ≠ k)
    (h0 : BT d Q0 ks k x = 0 ∨ BT d Q0 ks k y = 0) :
    BT d Q0 (ks ++ [k]) x y = BT d Q0 ks x y ∧ aTS d Q0 (ks ++ [k]) x y = aTS d Q0 ks x y := by
  have hBskew := BT_skew h ks
  refine ⟨?_, ?_⟩
  · rw [BT_apply, BT_apply, seedB_mutateS]
    simp only [mutate, hx, hy, or_self, if_false]
    rcases h0 with h0 | h0
    · have h' : (seedOf Q0 ks).B x k = 0 := (BT_zero_iff h ks x k).1 (by rw [hBskew, h0]; simp)
      simp [h', pos]
    · have h' : (seedOf Q0 ks).B k y = 0 := (BT_zero_iff h ks k y).1 h0
      simp [h', pos]
  · rw [aTS_mutate hST h hup ks k hx hy]
    rcases h0 with h0 | h0
    · have h' : (seedOf Q0 ks).B k x = 0 := (BT_zero_iff h ks k x).1 h0
      have hm : mcoef (seedOf Q0 ks) k x = 0 := by unfold mcoef; split_ifs <;> simp [h', pos]
      have ha : aTS d Q0 ks x k = 0 := aTS_zero hST h hup ks hx (by rw [hBskew, h0]; simp)
      rw [hm, ha]; ring
    · have h' : (seedOf Q0 ks).B k y = 0 := (BT_zero_iff h ks k y).1 h0
      have hm : mcoef (seedOf Q0 ks) k y = 0 := by unfold mcoef; split_ifs <;> simp [h', pos]
      have ha : aTS d Q0 ks k y = 0 := aTS_zero hST h hup ks (Ne.symm hy) h0
      rw [hm, ha]; ring

/-- **Seven's reduction** with signs: mutating at `k` with `p → k → q`, `p, q` unjoined. -/
lemma reduce_coreS (ks : List (Fin n)) (k : Fin n) {p q : Fin n}
    (hpk : 0 < BT d Q0 ks p k) (hkq : 0 < BT d Q0 ks k q)
    (hpq : BT d Q0 ks p q = 0) (hpq' : p ≠ q) :
    0 < BT d Q0 (ks ++ [k]) p q ∧
    (if 0 < aTS d Q0 (ks ++ [k]) p q then (1 : ℤ) else 0) =
      (if 0 < aTS d Q0 ks p k then 1 else 0) + (if 0 < aTS d Q0 ks k q then 1 else 0) := by
  have hBskew := BT_skew h ks
  have hp : p ≠ k := ne_of_BT_pos h hpk
  have hq : q ≠ k := (ne_of_BT_pos h hkq).symm
  have b1 : 0 < (seedOf Q0 ks).B p k := (BT_pos_iff h ks p k).1 hpk
  have b2 : 0 < (seedOf Q0 ks).B k q := (BT_pos_iff h ks k q).1 hkq
  have b0 : (seedOf Q0 ks).B p q = 0 := (BT_zero_iff h ks p q).1 hpq
  have hkp : (seedOf Q0 ks).B k p < 0 := (BT_neg_iff h ks k p).1 (by rw [hBskew]; linarith)
  refine ⟨?_, ?_⟩
  · rw [BT_apply, seedB_mutateS]
    simp only [mutate, hp, hq, or_self, if_false, b0]
    rw [show pos ((seedOf Q0 ks).B p k) = (seedOf Q0 ks).B p k from max_eq_left b1.le,
      show pos ((seedOf Q0 ks).B k q) = (seedOf Q0 ks).B k q from max_eq_left b2.le,
      show pos (-(seedOf Q0 ks).B p k) = 0 from max_eq_right (by linarith)]
    have := h.pos p
    have := mul_pos b1 b2
    nlinarith
  rw [aTS_mutate hST h hup ks k hp hq, aTS_zero hST h hup ks hpq' hpq]
  by_cases hg : Nonneg ((seedOf Q0 ks).cvec k)
  · have hmp : mcoef (seedOf Q0 ks) k p = 0 := by
      simp only [mcoef, if_pos hg]; exact max_eq_right hkp.le
    have hmq : mcoef (seedOf Q0 ks) k q = (seedOf Q0 ks).B k q := by
      simp only [mcoef, if_pos hg]; exact max_eq_left b2.le
    have hneg := green_outS hST h hup ks hg hkq
    rw [hmp, hmq, if_neg (not_lt.2 hneg.le)]
    by_cases ha : 0 < aTS d Q0 ks p k
    · rw [if_pos ha, if_pos (by nlinarith)]; norm_num
    · rw [if_neg ha, if_neg (by nlinarith)]; norm_num
  · have hmp : mcoef (seedOf Q0 ks) k p = -(seedOf Q0 ks).B k p := by
      simp only [mcoef, if_neg hg]; exact max_eq_left (by linarith)
    have hmq : mcoef (seedOf Q0 ks) k q = 0 := by
      simp only [mcoef, if_neg hg]; exact max_eq_right (by linarith)
    have hneg := red_inS hST h hup ks hg hpk
    rw [hmp, hmq, if_neg (not_lt.2 hneg.le)]
    have hkp' : 0 < -(seedOf Q0 ks).B k p := by linarith
    by_cases ha : 0 < aTS d Q0 ks k q
    · rw [if_pos ha, if_pos (by nlinarith)]; norm_num
    · rw [if_neg ha, if_neg (by nlinarith)]; norm_num

/-- **Non-oriented triangles**: `p → k → q` and `p → q`. -/
lemma triangle_coreS (ks : List (Fin n)) (k : Fin n) {p q : Fin n}
    (hpk : 0 < BT d Q0 ks p k) (hkq : 0 < BT d Q0 ks k q)
    (hpq : 0 < BT d Q0 ks p q) :
    (if 0 < aTS d Q0 ks p q then (1 : ℤ) else 0) =
      (if 0 < aTS d Q0 ks p k then 1 else 0) + (if 0 < aTS d Q0 ks k q then 1 else 0) := by
  have hBs := seedB_symz h ks
  have hBskew := BT_skew h ks
  have hp : p ≠ k := ne_of_BT_pos h hpk
  have hq : q ≠ k := (ne_of_BT_pos h hkq).symm
  have hpq' : p ≠ q := ne_of_BT_pos h hpq
  have b1 : 0 < (seedOf Q0 ks).B p k := (BT_pos_iff h ks p k).1 hpk
  have b2 : 0 < (seedOf Q0 ks).B k q := (BT_pos_iff h ks k q).1 hkq
  have hkp : (seedOf Q0 ks).B k p < 0 := (BT_neg_iff h ks k p).1 (by rw [hBskew]; linarith)
  have hB' : BT d Q0 (ks ++ [k]) p q = BT d Q0 ks p q + BT d Q0 ks p k * (seedOf Q0 ks).B k q := by
    simp only [BT_apply]
    rw [seedB_mutateS]
    simp only [mutate, hp, hq, or_self, if_false]
    rw [show pos ((seedOf Q0 ks).B p k) = (seedOf Q0 ks).B p k from max_eq_left b1.le,
      show pos ((seedOf Q0 ks).B k q) = (seedOf Q0 ks).B k q from max_eq_left b2.le,
      show pos (-(seedOf Q0 ks).B p k) = 0 from max_eq_right (by linarith)]
    ring
  set β1 := BT d Q0 ks p k
  set β2 := (seedOf Q0 ks).B k q
  set β3 := BT d Q0 ks p q
  have hX : 0 < β1 * β2 := mul_pos hpk b2
  have habs' := aTS_abs hST h hup (ks ++ [k]) hpq'
  rw [hB', aTS_mutate hST h hup ks k hp hq] at habs'
  rw [abs_of_pos (show 0 < β3 + β1 * β2 by linarith)] at habs'
  have h3 : aTS d Q0 ks p q = β3 ∨ aTS d Q0 ks p q = -β3 := by
    have := aTS_abs hST h hup ks hpq'; rw [abs_of_pos hpq] at this
    exact abs_eq hpq.le |>.1 this
  by_cases hg : Nonneg ((seedOf Q0 ks).cvec k)
  · have hmp : mcoef (seedOf Q0 ks) k p = 0 := by
      simp only [mcoef, if_pos hg]; exact max_eq_right hkp.le
    have hmq : mcoef (seedOf Q0 ks) k q = β2 := by
      simp only [mcoef, if_pos hg]; exact max_eq_left b2.le
    have hneg := green_outS hST h hup ks hg hkq
    rw [hmp, hmq] at habs'
    have h1 : aTS d Q0 ks p k = β1 ∨ aTS d Q0 ks p k = -β1 := by
      have := aTS_abs hST h hup ks hp; rw [abs_of_pos hpk] at this
      exact abs_eq hpk.le |>.1 this
    rw [if_neg (not_lt.2 hneg.le), add_zero]
    rcases h3 with h3 | h3 <;> rcases h1 with h1 | h1 <;> rw [h3, h1] at habs' <;> rw [h3, h1]
    · rw [if_pos hpq, if_pos hpk]
    · exfalso
      rcases abs_cases (β3 + β2 * -β1 + 0 * aTS d Q0 ks k q + 0 * β2 * (2 * d k)) with ⟨hh, -⟩ | ⟨hh, -⟩ <;>
        nlinarith
    · exfalso
      rcases abs_cases (-β3 + β2 * β1 + 0 * aTS d Q0 ks k q + 0 * β2 * (2 * d k)) with ⟨hh, -⟩ | ⟨hh, -⟩ <;>
        nlinarith
    · rw [if_neg (by linarith), if_neg (by linarith)]
  · have hmp : mcoef (seedOf Q0 ks) k p = -(seedOf Q0 ks).B k p := by
      simp only [mcoef, if_neg hg]; exact max_eq_left (by linarith)
    have hmq : mcoef (seedOf Q0 ks) k q = 0 := by
      simp only [mcoef, if_neg hg]; exact max_eq_right (by linarith)
    have hneg := red_inS hST h hup ks hg hpk
    rw [hmp, hmq] at habs'
    have hrel : -(seedOf Q0 ks).B k p * BT d Q0 ks k q = β1 * β2 := by
      simp only [β1, β2, BT_apply]
      have := hBs.2 k p
      linear_combination (-(seedOf Q0 ks).B k q) * this
    have h2 : aTS d Q0 ks k q = BT d Q0 ks k q ∨ aTS d Q0 ks k q = -BT d Q0 ks k q := by
      have := aTS_abs hST h hup ks (Ne.symm hq); rw [abs_of_pos hkq] at this
      exact abs_eq hkq.le |>.1 this
    rw [if_neg (not_lt.2 hneg.le), zero_add]
    rcases h3 with h3 | h3 <;> rcases h2 with h2 | h2 <;> rw [h3, h2] at habs' <;> rw [h3, h2]
    · rw [if_pos hpq, if_pos hkq]
    · exfalso
      rcases abs_cases (β3 + 0 * aTS d Q0 ks p k + -(seedOf Q0 ks).B k p * -BT d Q0 ks k q +
        -(seedOf Q0 ks).B k p * 0 * (2 * d k)) with ⟨hh, -⟩ | ⟨hh, -⟩ <;> nlinarith
    · exfalso
      rcases abs_cases (-β3 + 0 * aTS d Q0 ks p k + -(seedOf Q0 ks).B k p * BT d Q0 ks k q +
        -(seedOf Q0 ks).B k p * 0 * (2 * d k)) with ⟨hh, -⟩ | ⟨hh, -⟩ <;> nlinarith
    · rw [if_neg (by linarith), if_neg (by linarith)]

/-- **Sources**: mutating at `k` with `k → p`, `k → q` keeps the signed count of the two edges. -/
lemma source_coreS (ks : List (Fin n)) (k : Fin n) {p q : Fin n}
    (hkp : 0 < BT d Q0 ks k p) (hkq : 0 < BT d Q0 ks k q) :
    ((if 0 < BT d Q0 (ks ++ [k]) p k ∧ 0 < aTS d Q0 (ks ++ [k]) p k then (1 : ℤ) else 0) -
        (if BT d Q0 (ks ++ [k]) p k < 0 ∧ 0 < aTS d Q0 (ks ++ [k]) p k then 1 else 0)) +
      ((if 0 < BT d Q0 (ks ++ [k]) k q ∧ 0 < aTS d Q0 (ks ++ [k]) k q then 1 else 0) -
        (if BT d Q0 (ks ++ [k]) k q < 0 ∧ 0 < aTS d Q0 (ks ++ [k]) k q then 1 else 0)) =
    ((if 0 < BT d Q0 ks p k ∧ 0 < aTS d Q0 ks p k then 1 else 0) -
        (if BT d Q0 ks p k < 0 ∧ 0 < aTS d Q0 ks p k then 1 else 0)) +
      ((if 0 < BT d Q0 ks k q ∧ 0 < aTS d Q0 ks k q then 1 else 0) -
        (if BT d Q0 ks k q < 0 ∧ 0 < aTS d Q0 ks k q then 1 else 0)) := by
  have hBskew := BT_skew h ks
  have hp : p ≠ k := (ne_of_BT_pos h hkp).symm
  have hq : q ≠ k := (ne_of_BT_pos h hkq).symm
  have hpk : BT d Q0 ks p k < 0 := by rw [hBskew]; linarith
  have b1 : 0 < (seedOf Q0 ks).B k p := (BT_pos_iff h ks k p).1 hkp
  have b2 : 0 < (seedOf Q0 ks).B k q := (BT_pos_iff h ks k q).1 hkq
  have hB1 : BT d Q0 (ks ++ [k]) p k = BT d Q0 ks k p := by
    rw [BT_mutate_col, hBskew, neg_neg]
  have hB2 : BT d Q0 (ks ++ [k]) k q = -BT d Q0 ks k q := BT_mutate_row ks k q
  have ha1 : aTS d Q0 (ks ++ [k]) p k = -(aTS d Q0 ks k p + mcoef (seedOf Q0 ks) k p * (2 * d k)) := by
    rw [aTS_symm h, aTS_mutate_k hST h hup ks k hp]
  have ha2 := aTS_mutate_k hST h hup ks k hq
  rw [hB1, hB2, ha1, ha2, aTS_symm h ks p k]
  simp only [hkp, hpk, hkq, true_and, not_lt.2 hpk.le, not_lt.2 hkp.le, not_lt.2 hkq.le, false_and,
    if_false, show ¬ (0 < -BT d Q0 ks k q) by linarith, show -BT d Q0 ks k q < 0 by linarith]
  have r1 : BT d Q0 ks k p = d k * (seedOf Q0 ks).B k p := BT_apply ks k p
  have r2 : BT d Q0 ks k q = d k * (seedOf Q0 ks).B k q := BT_apply ks k q
  by_cases hg : Nonneg ((seedOf Q0 ks).cvec k)
  · have hmp : mcoef (seedOf Q0 ks) k p = (seedOf Q0 ks).B k p := by
      simp only [mcoef, if_pos hg]; exact max_eq_left b1.le
    have hmq : mcoef (seedOf Q0 ks) k q = (seedOf Q0 ks).B k q := by
      simp only [mcoef, if_pos hg]; exact max_eq_left b2.le
    have e1 := green_outS hST h hup ks hg hkp
    have e2 := green_outS hST h hup ks hg hkq
    have f1 := aTS_abs hST h hup ks (Ne.symm hp)
    have f2 := aTS_abs hST h hup ks (Ne.symm hq)
    rw [abs_of_neg e1, abs_of_pos hkp] at f1
    rw [abs_of_neg e2, abs_of_pos hkq] at f2
    rw [hmp, hmq, if_neg (not_lt.2 e1.le), if_neg (not_lt.2 e2.le),
      if_neg (by nlinarith), if_neg (by nlinarith)]
  · have hmp : mcoef (seedOf Q0 ks) k p = 0 := by
      simp only [mcoef, if_neg hg]; exact max_eq_right (by linarith)
    have hmq : mcoef (seedOf Q0 ks) k q = 0 := by
      simp only [mcoef, if_neg hg]; exact max_eq_right (by linarith)
    have n1 : aTS d Q0 ks k p ≠ 0 := fun h0 => by
      have := aTS_abs hST h hup ks (Ne.symm hp); rw [h0, abs_zero] at this
      have := abs_pos.2 hkp.ne'; linarith
    have n2 : aTS d Q0 ks k q ≠ 0 := fun h0 => by
      have := aTS_abs hST h hup ks (Ne.symm hq); rw [h0, abs_zero] at this
      have := abs_pos.2 hkq.ne'; linarith
    rw [hmp, hmq]
    simp only [zero_mul, add_zero]
    rcases lt_or_gt_of_ne n1 with h1 | h1 <;> rcases lt_or_gt_of_ne n2 with h2 | h2 <;>
      simp [h1, h2, not_lt.2 h1.le, not_lt.2 h2.le]

end Seven

end QuiverMutation.SkewP
