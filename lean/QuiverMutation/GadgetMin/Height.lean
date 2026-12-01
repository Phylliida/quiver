import QuiverMutation.GadgetMin.Walk

/-!
# Connected three-vertex blocks: the active height (milestone GM4)

`docs/size-reduction/GADGET-MIN.md`, §3 (Lemma 5 of the external proof).

The active block of three vertices is recorded by `e k = P_{k+1,k+2}` (`ev`), and `μ_k` acts by
`emut k` (`ev_gmutate'`). With `Hgt e = Σ |e k|`:

* `conn_emut`: connectivity (two nonzero edges) is preserved;
* **`Hgt_L1`**: if `μ_k` decreases `Hgt` at a connected even block, every other move increases it;
* `acyc_pres`: at an acyclic connected block an `Hgt`-preserving move has `corr = 0` (a source or a
  sink), so it fixes the weights and gives an acyclic block (`not_cyc_emut_of_corr`);
* `cyc_pres`: at a cyclic block an `Hgt`-preserving move gives `−e`; `cyc_nonMarkov`: a cyclic
  non-Markov block has a move that does not preserve `Hgt`;
* **`walk_H_const`**: along a cyclically reduced walk of a gadget (even active block), `Hgt` is
  constant (Corollary 3.3), and **`IsGadget.cyc_nonMarkov_zero`**: the shift of such a walk
  from a cyclic non-Markov block is `0`.
-/

namespace GadgetMin

open QuiverMutation Tang Matrix

/-! ### Arithmetic of `e : Fin 3 → ℤ` -/

/-- The action of `μ_k` on `e`. -/
def emut (k : Fin 3) (e : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun j => if j = k then e k - corr (e (k + 1)) (e (k + 2)) else -e j

/-- The active height. -/
def Hgt (e : Fin 3 → ℤ) : ℤ := |e 0| + |e 1| + |e 2|

/-- At least two nonzero edges. -/
def Conn (e : Fin 3 → ℤ) : Prop := (e 0 ≠ 0 ∧ e 1 ≠ 0) ∨ (e 1 ≠ 0 ∧ e 2 ≠ 0) ∨ (e 0 ≠ 0 ∧ e 2 ≠ 0)

/-- A cyclically oriented triangle. -/
def Cyc (e : Fin 3 → ℤ) : Prop := (0 < e 0 ∧ 0 < e 1 ∧ 0 < e 2) ∨ (e 0 < 0 ∧ e 1 < 0 ∧ e 2 < 0)

/-- The Markov quiver `±(2, 2, 2)`. -/
def Markov (e : Fin 3 → ℤ) : Prop := (e 0 = 2 ∧ e 1 = 2 ∧ e 2 = 2) ∨ (e 0 = -2 ∧ e 1 = -2 ∧ e 2 = -2)

/-- All edges even. -/
def EvenE (e : Fin 3 → ℤ) : Prop := ∀ k, Even (e k)

lemma corr_pp {b c : ℤ} (hb : 0 < b) (hc : 0 < c) : corr b c = b * c := by
  rw [corr, pos_of_nonneg hb.le, pos_of_nonneg hc.le, pos_of_nonpos (by linarith),
    pos_of_nonpos (by linarith)]; ring

lemma corr_nn {b c : ℤ} (hb : b < 0) (hc : c < 0) : corr b c = -(b * c) := by
  rw [corr, pos_of_nonpos hb.le, pos_of_nonpos hc.le, pos_of_nonneg (by linarith),
    pos_of_nonneg (by linarith)]; ring

lemma corr_mixed {b c : ℤ} (h : ¬ (0 < b ∧ 0 < c)) (h' : ¬ (b < 0 ∧ c < 0)) : corr b c = 0 := by
  rcases le_total 0 b with hb | hb <;> rcases le_total 0 c with hc | hc
  · have : b = 0 ∨ c = 0 := by
      by_contra hh; push Not at hh
      exact h ⟨lt_of_le_of_ne hb (Ne.symm hh.1), lt_of_le_of_ne hc (Ne.symm hh.2)⟩
    rcases this with rfl | rfl <;> simp
  · rw [corr, pos_of_nonpos hc, pos_of_nonpos (neg_nonpos.2 hb)]; ring
  · rw [corr, pos_of_nonpos hb, pos_of_nonpos (neg_nonpos.2 hc)]; ring
  · have : b = 0 ∨ c = 0 := by
      by_contra hh; push Not at hh
      exact h' ⟨lt_of_le_of_ne hb hh.1, lt_of_le_of_ne hc hh.2⟩
    rcases this with rfl | rfl <;> simp

lemma two_le_of_even {x : ℤ} (he : Even x) (hx : 0 < x) : 2 ≤ x := by
  obtain ⟨r, rfl⟩ := he; omega

lemma le_neg_two_of_even {x : ℤ} (he : Even x) (hx : x < 0) : x ≤ -2 := by
  obtain ⟨r, rfl⟩ := he; omega

/-- The core inequality of `Hgt_L1`. -/
lemma core_L1 {a b c : ℤ} (hb : Even b) (hc : Even c) (h : |a - corr b c| < |a|) :
    |b| < |b - corr c a| := by
  by_cases hpp : 0 < b ∧ 0 < c
  · rw [corr_pp hpp.1 hpp.2] at h
    have hb2 := two_le_of_even hb hpp.1
    have hc2 := two_le_of_even hc hpp.2
    have ha : 0 < a := by
      by_contra ha; push Not at ha
      rw [abs_of_nonpos ha, abs_of_nonpos (by nlinarith)] at h; nlinarith
    rw [abs_of_pos ha, abs_lt] at h
    rw [corr_pp hpp.2 ha, abs_of_pos hpp.1, lt_abs]
    right; nlinarith
  by_cases hnn : b < 0 ∧ c < 0
  · rw [corr_nn hnn.1 hnn.2] at h
    have hb2 := le_neg_two_of_even hb hnn.1
    have hc2 := le_neg_two_of_even hc hnn.2
    have ha : a < 0 := by
      by_contra ha; push Not at ha
      rw [abs_of_nonneg ha, abs_of_nonneg (by nlinarith)] at h; nlinarith
    rw [abs_of_neg ha, abs_lt] at h
    rw [corr_nn hnn.2 ha, abs_of_neg hnn.1, lt_abs]
    left; nlinarith
  rw [corr_mixed hpp hnn, sub_zero] at h
  exact absurd h (lt_irrefl _)

lemma Hgt_rot (e : Fin 3 → ℤ) (k : Fin 3) : Hgt e = |e k| + |e (k + 1)| + |e (k + 2)| := by
  fin_cases k <;> simp [Hgt] <;> ring

lemma Hgt_emut (e : Fin 3 → ℤ) (k : Fin 3) :
    Hgt (emut k e) = |e k - corr (e (k + 1)) (e (k + 2))| + |e (k + 1)| + |e (k + 2)| := by
  rw [Hgt_rot _ k]
  have h1 : (k + 1 : Fin 3) ≠ k := by fin_cases k <;> decide
  have h2 : (k + 2 : Fin 3) ≠ k := by fin_cases k <;> decide
  simp [emut, h1, h2]

lemma emut_lt_iff (e : Fin 3 → ℤ) (k : Fin 3) :
    Hgt (emut k e) < Hgt e ↔ |e k - corr (e (k + 1)) (e (k + 2))| < |e k| := by
  rw [Hgt_emut, Hgt_rot e k]; constructor <;> intro h <;> linarith

lemma emut_eq_iff (e : Fin 3 → ℤ) (k : Fin 3) :
    Hgt (emut k e) = Hgt e ↔ |e k - corr (e (k + 1)) (e (k + 2))| = |e k| := by
  rw [Hgt_emut, Hgt_rot e k]; constructor <;> intro h <;> linarith

/-- **(L1) for the active height.** -/
theorem Hgt_L1 {e : Fin 3 → ℤ} (he : EvenE e) {k k' : Fin 3} (hk : Hgt (emut k e) < Hgt e)
    (hk' : k' ≠ k) : Hgt e < Hgt (emut k' e) := by
  rw [emut_lt_iff] at hk
  have hgt : ∀ j : Fin 3, Hgt e < Hgt (emut j e) ↔
      |e j| < |e j - corr (e (j + 1)) (e (j + 2))| := by
    intro j; rw [Hgt_emut, Hgt_rot e j]; constructor <;> intro h <;> linarith
  rcases fin3_other hk' with rfl | rfl
  · rw [hgt]
    have := core_L1 (he (k + 1)) (he (k + 2)) hk
    simpa [show k + 1 + 1 = k + 2 by fin_cases k <;> rfl, show k + 1 + 2 = k by fin_cases k <;> rfl]
      using this
  · rw [hgt]
    rw [corr_comm] at hk
    have := core_L1 (he (k + 2)) (he (k + 1)) hk
    rw [corr_comm] at this
    simpa [show k + 2 + 1 = k by fin_cases k <;> rfl, show k + 2 + 2 = k + 1 by fin_cases k <;> rfl]
      using this

lemma emut_apply_self (e : Fin 3 → ℤ) (k : Fin 3) :
    emut k e k = e k - corr (e (k + 1)) (e (k + 2)) := by simp [emut]

lemma emut_apply_of_ne (e : Fin 3 → ℤ) {k j : Fin 3} (h : j ≠ k) : emut k e j = -e j := by
  simp [emut, h]

lemma conn_rot (e : Fin 3 → ℤ) (k : Fin 3) : Conn e ↔
    ((e k ≠ 0 ∧ e (k + 1) ≠ 0) ∨ (e (k + 1) ≠ 0 ∧ e (k + 2) ≠ 0) ∨ (e k ≠ 0 ∧ e (k + 2) ≠ 0)) := by
  fin_cases k <;> simp [Conn] <;> tauto

lemma cyc_rot (e : Fin 3 → ℤ) (k : Fin 3) : Cyc e ↔
    ((0 < e k ∧ 0 < e (k + 1) ∧ 0 < e (k + 2)) ∨ (e k < 0 ∧ e (k + 1) < 0 ∧ e (k + 2) < 0)) := by
  fin_cases k <;> simp [Cyc] <;> tauto

lemma succ_ne (k : Fin 3) : (k + 1 : Fin 3) ≠ k := by fin_cases k <;> decide
lemma succ2_ne (k : Fin 3) : (k + 2 : Fin 3) ≠ k := by fin_cases k <;> decide

lemma conn_emut {e : Fin 3 → ℤ} (hc : Conn e) (k : Fin 3) : Conn (emut k e) := by
  rw [conn_rot _ k] at hc ⊢
  rw [emut_apply_self, emut_apply_of_ne _ (succ_ne k), emut_apply_of_ne _ (succ2_ne k)]
  by_cases hb : e (k + 1) = 0
  · rw [hb, corr_zero_left, sub_zero]; simp only [hb] at hc ⊢; simp at hc ⊢; tauto
  by_cases hc2 : e (k + 2) = 0
  · rw [hc2, corr_zero_right, sub_zero]; simp only [hc2] at hc ⊢; simp at hc ⊢; tauto
  · right; left; exact ⟨neg_ne_zero.2 hb, neg_ne_zero.2 hc2⟩

lemma corr_ne_zero_cases {b c : ℤ} (h : corr b c ≠ 0) : (0 < b ∧ 0 < c) ∨ (b < 0 ∧ c < 0) := by
  by_contra hh; push Not at hh
  exact h (corr_mixed (fun h' => (not_lt.2 (hh.1 h'.1)) h'.2) (fun h' => (not_lt.2 (hh.2 h'.1)) h'.2))

/-- At an acyclic connected block, an `Hgt`-preserving move is at a source or a sink. -/
lemma acyc_pres {e : Fin 3 → ℤ} (hnc : ¬ Cyc e) {k : Fin 3} (hp : Hgt (emut k e) = Hgt e) :
    corr (e (k + 1)) (e (k + 2)) = 0 := by
  rw [emut_eq_iff] at hp
  rw [cyc_rot _ k] at hnc
  by_contra hne
  rcases corr_ne_zero_cases hne with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · rw [corr_pp hb hc] at hp
    have ha : e k ≤ 0 := by by_contra ha; push Not at ha; exact hnc (Or.inl ⟨ha, hb, hc⟩)
    have hbc : 0 < e (k + 1) * e (k + 2) := mul_pos hb hc
    rw [abs_of_nonpos ha, abs_of_nonpos (by linarith)] at hp; linarith
  · rw [corr_nn hb hc] at hp
    have ha : 0 ≤ e k := by by_contra ha; push Not at ha; exact hnc (Or.inr ⟨ha, hb, hc⟩)
    have hbc : 0 < e (k + 1) * e (k + 2) := mul_pos_of_neg_of_neg hb hc
    rw [abs_of_nonneg ha, abs_of_nonneg (by linarith)] at hp; linarith

lemma not_cyc_emut_of_corr {e : Fin 3 → ℤ} {k : Fin 3} (h0 : corr (e (k + 1)) (e (k + 2)) = 0) :
    ¬ Cyc (emut k e) := by
  rw [cyc_rot _ k, emut_apply_self, emut_apply_of_ne _ (succ_ne k), emut_apply_of_ne _ (succ2_ne k)]
  rintro (⟨_, hb, hc⟩ | ⟨_, hb, hc⟩)
  · rw [corr_nn (by linarith) (by linarith)] at h0
    have : 0 < e (k + 1) * e (k + 2) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    linarith
  · rw [corr_pp (by linarith) (by linarith)] at h0
    have : 0 < e (k + 1) * e (k + 2) := mul_pos (by linarith) (by linarith)
    linarith

lemma abs_emut_of_corr {e : Fin 3 → ℤ} {k : Fin 3} (h0 : corr (e (k + 1)) (e (k + 2)) = 0)
    (j : Fin 3) : |emut k e j| = |e j| := by
  by_cases hj : j = k
  · subst hj; rw [emut_apply_self, h0, sub_zero]
  · rw [emut_apply_of_ne _ hj, abs_neg]

/-- At a cyclic block, an `Hgt`-preserving move gives `−e`. -/
lemma cyc_pres {e : Fin 3 → ℤ} (hc : Cyc e) {k : Fin 3} (hp : Hgt (emut k e) = Hgt e) :
    emut k e = -e := by
  funext j
  by_cases hj : j = k
  · subst hj
    rw [emut_apply_self, Pi.neg_apply]
    rw [emut_eq_iff] at hp
    rw [cyc_rot _ j] at hc
    rcases hc with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · rw [corr_pp hb hc] at hp ⊢
      have hbc : 0 < e (j + 1) * e (j + 2) := mul_pos hb hc
      rcases abs_eq (abs_nonneg (e j)) |>.1 hp with h1 | h1 <;>
        rw [abs_of_pos ha] at h1 <;> linarith
    · rw [corr_nn hb hc] at hp ⊢
      have hbc : 0 < e (j + 1) * e (j + 2) := mul_pos_of_neg_of_neg hb hc
      rcases abs_eq (abs_nonneg (e j)) |>.1 hp with h1 | h1 <;>
        rw [abs_of_neg ha] at h1 <;> linarith
  · rw [emut_apply_of_ne _ hj, Pi.neg_apply]

/-- A cyclic non-Markov block has a move that does not preserve `Hgt`. -/
lemma cyc_nonMarkov {e : Fin 3 → ℤ} (hc : Cyc e) (hm : ¬ Markov e) :
    ∃ k, Hgt (emut k e) ≠ Hgt e := by
  by_contra hh
  push Not at hh
  have key : ∀ k, corr (e (k + 1)) (e (k + 2)) = 2 * e k := by
    intro k
    have := congrFun (cyc_pres hc (hh k)) k
    rw [emut_apply_self, Pi.neg_apply] at this
    linarith
  have k0 := key 0; have k1 := key 1; have k2 := key 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at k0 k1 k2
  apply hm
  rcases hc with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · rw [corr_pp h1 h2] at k0; rw [corr_pp h2 h0] at k1; rw [corr_pp h0 h1] at k2
    have e10 : e 1 = e 0 := by
      have : (e 1 - e 0) * (e 2 + 2) = 0 := by linear_combination k0 - k1
      rcases mul_eq_zero.1 this with h | h <;> linarith
    have e20 : e 2 = e 0 := by
      have : (e 2 - e 0) * (e 1 + 2) = 0 := by linear_combination k0 - k2
      rcases mul_eq_zero.1 this with h | h <;> linarith
    rw [e10, e20] at k0
    have : e 0 * (e 0 - 2) = 0 := by linear_combination k0
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · left; refine ⟨by linarith, by linarith, by linarith⟩
  · rw [corr_nn h1 h2] at k0; rw [corr_nn h2 h0] at k1; rw [corr_nn h0 h1] at k2
    have e10 : e 1 = e 0 := by
      have : (e 1 - e 0) * (e 2 - 2) = 0 := by linear_combination k1 - k0
      rcases mul_eq_zero.1 this with h | h <;> linarith
    have e20 : e 2 = e 0 := by
      have : (e 2 - e 0) * (e 1 - 2) = 0 := by linear_combination k2 - k0
      rcases mul_eq_zero.1 this with h | h <;> linarith
    rw [e10, e20] at k0
    have : e 0 * (e 0 + 2) = 0 := by linear_combination -k0
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · right; refine ⟨by linarith, by linarith, by linarith⟩

lemma emut_neg (e : Fin 3 → ℤ) (k : Fin 3) : emut k (-e) = -emut k e := by
  funext j; simp only [emut, Pi.neg_apply, corr_neg_neg]; split_ifs <;> ring

lemma Hgt_neg (e : Fin 3 → ℤ) : Hgt (-e) = Hgt e := by simp [Hgt]

lemma cyc_neg {e : Fin 3 → ℤ} (h : Cyc e) : Cyc (-e) := by
  rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · right; simp only [Pi.neg_apply]; exact ⟨by linarith, by linarith, by linarith⟩
  · left; simp only [Pi.neg_apply]; exact ⟨by linarith, by linarith, by linarith⟩

/-! ### The walk of a gadget -/

lemma ev_gmutate' {B : Matrix (Idx 3) (Idx 3) ℤ} (hB : GIsSkew B) (k : Fin 3) :
    ev (gmutate (.inl k) B) = emut k (ev B) := funext fun j => ev_gmutate hB k j

lemma ev_add_sh (B : Matrix (Idx 3) (Idx 3) ℤ) (c : ℤ) : ev (B + c • sh01 3) = ev B := by
  funext j
  simp only [ev, add_apply, smul_apply, sh01, sh_apply_of_ne Sum.inl_ne_inr Sum.inl_ne_inr,
    smul_zero, add_zero]

lemma evenE_ev {B : Matrix (Idx 3) (Idx 3) ℤ} (hE : ∀ a b, Even (B (.inl a) (.inl b))) :
    EvenE (ev B) := fun _ => hE _ _

section WalkH

variable {G : Matrix (Idx 3) (Idx 3) ℤ} {w : List (Fin 3)} {δ : ℤ}

lemma ev_sseq_succ (hG : GIsSkew G) (kk : ℕ → Fin 3) (t : ℕ) :
    ev (sseq G kk (t + 1)) = emut (kk t) (ev (sseq G kk t)) :=
  ev_gmutate' (skew_sseq hG kk t) _

lemma ev_sseq_back (hG : GIsSkew G) (kk : ℕ → Fin 3) (t : ℕ) :
    emut (kk t) (ev (sseq G kk (t + 1))) = ev (sseq G kk t) := by
  rw [← ev_gmutate' (skew_sseq hG kk (t + 1)), sseq_succ, gmutate_gmutate]

lemma conn_sseq (hc : Conn (ev G)) (hG : GIsSkew G) (kk : ℕ → Fin 3) (t : ℕ) :
    Conn (ev (sseq G kk t)) := by
  induction t with
  | zero => exact hc
  | succ t ih => rw [ev_sseq_succ hG]; exact conn_emut ih _

/-- **The active height is constant along a cyclically reduced walk** (Corollary 3.3). -/
theorem walk_H_const (h : IsGadget 3 G w δ) (hw : 0 < w.length)
    (hred : ∀ t, kseq w hw t ≠ kseq w hw (t + 1)) :
    ∀ t, Hgt (ev (sseq G (kseq w hw) t)) = Hgt (ev G) := by
  refine seq_const (fun t => Hgt (ev (sseq G (kseq w hw) t))) hw
    (pot_per hw h (fun B => Hgt (ev B)) (fun B => by simp only [ev_add_sh])) ?_
  intro t hlt
  simp only at hlt ⊢
  rw [ev_sseq_succ h.1 _ (t + 1)] at hlt
  have hE := evenE_ev (even_sseq h.2.1 (kseq w hw) (t + 1))
  have := Hgt_L1 hE hlt (hred t)
  rwa [ev_sseq_back h.1] at this

lemma walk_H_pres (h : IsGadget 3 G w δ) (hw : 0 < w.length)
    (hred : ∀ t, kseq w hw t ≠ kseq w hw (t + 1)) (t : ℕ) :
    Hgt (emut (kseq w hw t) (ev (sseq G (kseq w hw) t))) = Hgt (ev (sseq G (kseq w hw) t)) := by
  rw [← ev_sseq_succ h.1, walk_H_const h hw hred, walk_H_const h hw hred]

/-- **A cyclic non-Markov block admits no gadget.** -/
theorem IsGadget.cyc_nonMarkov_zero (h : IsGadget 3 G w δ) (hw : 0 < w.length)
    (hred : ∀ t, kseq w hw t ≠ kseq w hw (t + 1)) (hc : Cyc (ev G)) (hm : ¬ Markov (ev G)) :
    δ = 0 := by
  obtain ⟨k, hk⟩ := cyc_nonMarkov hc hm
  have hpm : ∀ t, ev (sseq G (kseq w hw) t) = ev G ∨ ev (sseq G (kseq w hw) t) = -ev G := by
    intro t
    induction t with
    | zero => exact Or.inl rfl
    | succ t ih =>
      have hp := walk_H_pres h hw hred t
      rw [ev_sseq_succ h.1]
      rcases ih with e | e <;> rw [e] at hp ⊢
      · right; exact cyc_pres hc hp
      · left; rw [cyc_pres (cyc_neg hc) hp, neg_neg]
  refine h.two_index3 k fun hkw => ?_
  obtain ⟨t, ht⟩ := exists_kseq_eq hw hkw
  have hp := walk_H_pres h hw hred t
  rw [ht] at hp
  rcases hpm t with e | e <;> rw [e] at hp
  · exact hk hp
  · rw [emut_neg, Hgt_neg, Hgt_neg] at hp; exact hk hp

end WalkH

end GadgetMin
