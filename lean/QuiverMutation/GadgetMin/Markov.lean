import QuiverMutation.GadgetMin.Height

/-!
# The Markov block (milestone GM5)

`docs/size-reduction/GADGET-MIN.md`, §5 (replaces Lemmas 8–10 of the external proof).

At a Markov state `e = ±(2, 2, 2)` every move gives `−e`, and the f-row `q` moves by `qmP` (for
`e = (2,2,2)`; for `−(2,2,2)` by `q ↦ −qmP k (−q)`). The potential is `Φ = 2h + ψ` (`PhiP`, `PhiN`), and
`avoidP` is an index that a constant-`Φ` walk never uses.

* Brute-force facts for `e = (2,2,2)`, checked by `omega` after splitting the signs of `q`:
  (M1) `M1v` — (L1) for `Φ`; (A1) `A1v` — the move at `avoidP` does not preserve `Φ`;
  (A2) `A2v` — `Φ`-preserving moves keep `avoidP`.
* `delta_zero_of_qk_zero`: if the f-row vanishes at every mutated vertex, the shift is `0`.
* **`IsGadget.markov_zero`**: a cyclically reduced gadget walk from a Markov block has shift `0`.
-/

namespace GadgetMin

open QuiverMutation Tang Matrix

/-! ### Arithmetic at `e = (2, 2, 2)` -/

/-- The tie-breaking bit `ψ` at `e = (2, 2, 2)`. -/
def psiP (a b c : ℤ) : ℤ :=
  if (a = 0 ∧ b < 0 ∧ 0 < c) ∨ (b = 0 ∧ c < 0 ∧ 0 < a) ∨ (c = 0 ∧ a < 0 ∧ 0 < b) then 1 else 0

/-- `|a| + |b| + |c|`. -/
def hq (a b c : ℤ) : ℤ := max a (-a) + max b (-b) + max c (-c)

/-- `Φ` at `e = (2, 2, 2)`. -/
def PhiP (a b c : ℤ) : ℤ := 2 * hq a b c + psiP a b c

/-- `Φ` at `e = −(2, 2, 2)`. -/
def PhiN (a b c : ℤ) : ℤ := 2 * hq a b c + psiP (-a) (-b) (-c)

/-- An index never used by a constant-`Φ` walk (as an integer `0, 1, 2`). -/
def avoidP (a b c : ℤ) : ℤ :=
  if b = 0 ∧ c = 0 then 0 else if a = 0 ∧ c = 0 then 1 else if a = 0 ∧ b = 0 then 2
  else if a = 0 then (if (0 < b ∧ 0 < c) ∨ (b < 0 ∧ c < 0) then 1 else 0)
  else if b = 0 then (if (0 < a ∧ 0 < c) ∨ (a < 0 ∧ c < 0) then 2 else 1)
  else if c = 0 then (if (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) then 0 else 2)
  else if 0 < a ∧ b < 0 then 2 else if 0 < b ∧ c < 0 then 0 else if 0 < c ∧ a < 0 then 1 else 0

/-- The f-row mutation at `e = (2, 2, 2)`. -/
def qmP (k : Fin 3) (q : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun j => if j = k then -q k else if j = k + 1 then q j + 2 * max (q k) 0
    else q j - 2 * max (-q k) 0

def PhiPv (q : Fin 3 → ℤ) : ℤ := PhiP (q 0) (q 1) (q 2)
def PhiNv (q : Fin 3 → ℤ) : ℤ := PhiN (q 0) (q 1) (q 2)
def avoidPv (q : Fin 3 → ℤ) : ℤ := avoidP (q 0) (q 1) (q 2)

set_option hygiene false in
/-- Evaluate at literal indices, split the signs of `q`, resolve `max`/`if`, and call `omega`. -/
macro "markov_bf" : tactic => `(tactic| (
  simp only [PhiPv, PhiNv, avoidPv, qmP, Fin.isValue, Fin.reduceAdd, Fin.reduceEq, if_true,
    if_false, Pi.neg_apply, neg_neg]
  generalize q 0 = a; generalize q 1 = b; generalize q 2 = c
  rcases lt_trichotomy a 0 with h0 | h0 | h0 <;>
  rcases lt_trichotomy b 0 with h1 | h1 | h1 <;>
  rcases lt_trichotomy c 0 with h2 | h2 | h2 <;>
  simp only [PhiP, PhiN, psiP, hq, avoidP] <;>
  simp (disch := omega) only [max_eq_left, max_eq_right, if_pos, if_neg] <;>
  (try simp only [implies_true]) <;> omega))

section BruteForce

variable (q : Fin 3 → ℤ)

set_option maxHeartbeats 4000000

lemma M1_01 : PhiNv (qmP 0 q) < PhiPv q → PhiPv q < PhiNv (qmP 1 q) := by markov_bf
lemma M1_02 : PhiNv (qmP 0 q) < PhiPv q → PhiPv q < PhiNv (qmP 2 q) := by markov_bf
lemma M1_10 : PhiNv (qmP 1 q) < PhiPv q → PhiPv q < PhiNv (qmP 0 q) := by markov_bf
lemma M1_12 : PhiNv (qmP 1 q) < PhiPv q → PhiPv q < PhiNv (qmP 2 q) := by markov_bf
lemma M1_20 : PhiNv (qmP 2 q) < PhiPv q → PhiPv q < PhiNv (qmP 0 q) := by markov_bf
lemma M1_21 : PhiNv (qmP 2 q) < PhiPv q → PhiPv q < PhiNv (qmP 1 q) := by markov_bf

lemma A1_0 : ¬ (q 0 = 0 ∧ q 1 = 0 ∧ q 2 = 0) → avoidPv q = 0 → PhiNv (qmP 0 q) ≠ PhiPv q := by
  markov_bf
lemma A1_1 : ¬ (q 0 = 0 ∧ q 1 = 0 ∧ q 2 = 0) → avoidPv q = 1 → PhiNv (qmP 1 q) ≠ PhiPv q := by
  markov_bf
lemma A1_2 : ¬ (q 0 = 0 ∧ q 1 = 0 ∧ q 2 = 0) → avoidPv q = 2 → PhiNv (qmP 2 q) ≠ PhiPv q := by
  markov_bf

lemma A2_0 : PhiNv (qmP 0 q) = PhiPv q → avoidPv (-qmP 0 q) = avoidPv q := by markov_bf
lemma A2_1 : PhiNv (qmP 1 q) = PhiPv q → avoidPv (-qmP 1 q) = avoidPv q := by markov_bf
lemma A2_2 : PhiNv (qmP 2 q) = PhiPv q → avoidPv (-qmP 2 q) = avoidPv q := by markov_bf

end BruteForce

/-! ### Fin-level consequences -/

lemma fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp

lemma M1v (q : Fin 3 → ℤ) {k k' : Fin 3} (hk : k' ≠ k) (h : PhiNv (qmP k q) < PhiPv q) :
    PhiPv q < PhiNv (qmP k' q) := by
  rcases fin3_cases k with rfl | rfl | rfl <;> rcases fin3_cases k' with rfl | rfl | rfl <;>
    first
    | exact (hk rfl).elim
    | exact M1_01 q h
    | exact M1_02 q h
    | exact M1_10 q h
    | exact M1_12 q h
    | exact M1_20 q h
    | exact M1_21 q h

/-- An integer `0, 1, 2` as an element of `Fin 3`. -/
def toFin3 (z : ℤ) : Fin 3 := if z = 1 then 1 else if z = 2 then 2 else 0

lemma avoidP_cases (a b c : ℤ) : avoidP a b c = 0 ∨ avoidP a b c = 1 ∨ avoidP a b c = 2 := by
  unfold avoidP; split_ifs <;> simp

lemma A1v (q : Fin 3 → ℤ) (hq : ¬ (q 0 = 0 ∧ q 1 = 0 ∧ q 2 = 0)) :
    PhiNv (qmP (toFin3 (avoidPv q)) q) ≠ PhiPv q := by
  rcases avoidP_cases (q 0) (q 1) (q 2) with h | h | h
  · have e : toFin3 (avoidPv q) = 0 := by simp [toFin3, avoidPv, h]
    rw [e]; exact A1_0 q hq h
  · have e : toFin3 (avoidPv q) = 1 := by simp [toFin3, avoidPv, h]
    rw [e]; exact A1_1 q hq h
  · have e : toFin3 (avoidPv q) = 2 := by simp [toFin3, avoidPv, h]
    rw [e]; exact A1_2 q hq h

lemma A2v (q : Fin 3 → ℤ) {l : Fin 3} (h : PhiNv (qmP l q) = PhiPv q) :
    avoidPv (-qmP l q) = avoidPv q := by
  rcases fin3_cases l with rfl | rfl | rfl
  exacts [A2_0 q h, A2_1 q h, A2_2 q h]

lemma hq_neg (a b c : ℤ) : hq (-a) (-b) (-c) = hq a b c := by
  simp only [hq, neg_neg, max_comm (-a), max_comm (-b), max_comm (-c)]

lemma PhiNv_eq (q : Fin 3 → ℤ) : PhiNv q = PhiPv (-q) := by
  simp only [PhiNv, PhiPv, PhiN, PhiP, Pi.neg_apply, hq_neg]

lemma PhiPv_neg (q : Fin 3 → ℤ) : PhiPv (-q) = PhiNv q := (PhiNv_eq q).symm

lemma vec_zero_iff (q : Fin 3 → ℤ) : q = 0 ↔ (q 0 = 0 ∧ q 1 = 0 ∧ q 2 = 0) := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1, h2⟩; funext j; fin_cases j <;> simp [h0, h1, h2]

/-! ### Markov states of matrices -/

section Matrices

variable {B : Matrix (Idx 3) (Idx 3) ℤ}

/-- `e = (2, 2, 2)`. -/
def MarkovP (B : Matrix (Idx 3) (Idx 3) ℤ) : Prop := ∀ j, ev B j = 2
/-- `e = −(2, 2, 2)`. -/
def MarkovN (B : Matrix (Idx 3) (Idx 3) ℤ) : Prop := ∀ j, ev B j = -2

lemma forall_fin3 {P : Fin 3 → Prop} : (∀ j, P j) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h j => by
    rcases fin3_cases j with rfl | rfl | rfl
    exacts [h.1, h.2.1, h.2.2]⟩

lemma markov_iff (B : Matrix (Idx 3) (Idx 3) ℤ) : Markov (ev B) ↔ MarkovP B ∨ MarkovN B := by
  simp only [Markov, MarkovP, MarkovN, forall_fin3]

lemma corr_two (x : ℤ) : corr x 2 = 2 * max x 0 := by
  simp only [corr, pos]; norm_num; ring

lemma corr_neg_two (x : ℤ) : corr x (-2) = -(2 * max (-x) 0) := by
  simp only [corr, pos]; norm_num; ring

lemma markovP_gmutate (hB : GIsSkew B) (hP : MarkovP B) (k : Fin 3) :
    MarkovN (gmutate (.inl k) B) := by
  intro j
  have hP' : ∀ i, ev B i = 2 := hP
  rw [ev_gmutate hB]
  split_ifs <;> norm_num [hP', corr_two]

lemma markovN_gmutate (hB : GIsSkew B) (hN : MarkovN B) (k : Fin 3) :
    MarkovP (gmutate (.inl k) B) := by
  intro j
  have hN' : ∀ i, ev B i = -2 := hN
  rw [ev_gmutate hB]
  split_ifs <;> norm_num [hN', corr_neg_two]

lemma markov_gmutate (hB : GIsSkew B) (hM : Markov (ev B)) (k : Fin 3) :
    Markov (ev (gmutate (.inl k) B)) := by
  rw [markov_iff] at hM ⊢
  rcases hM with hP | hN
  · exact Or.inr (markovP_gmutate hB hP k)
  · exact Or.inl (markovN_gmutate hB hN k)

lemma qv_gmutate_P (hB : GIsSkew B) (hP : MarkovP B) (k : Fin 3) :
    qv (gmutate (.inl k) B) 0 = qmP k (qv B 0) := by
  funext j
  rw [qv_gmutate hB, hP, hP]
  simp only [qmP, corr_two, corr_neg_two]
  split_ifs <;> ring

lemma qv_gmutate_N (hB : GIsSkew B) (hN : MarkovN B) (k : Fin 3) :
    qv (gmutate (.inl k) B) 0 = -qmP k (-qv B 0) := by
  funext j
  rw [qv_gmutate hB, hN, hN]
  simp only [qmP, Pi.neg_apply, neg_neg, corr_two, corr_neg_two]
  split_ifs <;> ring

/-- The potential `Φ` of a Markov state. -/
def Phim (B : Matrix (Idx 3) (Idx 3) ℤ) : ℤ :=
  if 0 < ev B 0 then PhiPv (qv B 0) else PhiNv (qv B 0)

/-- The avoided index of a Markov state (as an integer). -/
def avoidm (B : Matrix (Idx 3) (Idx 3) ℤ) : ℤ :=
  if 0 < ev B 0 then avoidPv (qv B 0) else avoidPv (-qv B 0)

lemma Phim_P (hP : MarkovP B) : Phim B = PhiPv (qv B 0) := by simp [Phim, hP 0]
lemma Phim_N (hN : MarkovN B) : Phim B = PhiNv (qv B 0) := by simp [Phim, hN 0]
lemma avoidm_P (hP : MarkovP B) : avoidm B = avoidPv (qv B 0) := by simp [avoidm, hP 0]
lemma avoidm_N (hN : MarkovN B) : avoidm B = avoidPv (-qv B 0) := by simp [avoidm, hN 0]

lemma qv_add_sh (B : Matrix (Idx 3) (Idx 3) ℤ) (c : ℤ) (r : Fin 2) :
    qv (B + c • sh01 3) r = qv B r := by
  funext j
  simp only [qv, add_apply, smul_apply, sh01, sh, smul_eq_mul]
  simp

lemma Phim_add_sh (B : Matrix (Idx 3) (Idx 3) ℤ) (c : ℤ) : Phim (B + c • sh01 3) = Phim B := by
  simp only [Phim, ev_add_sh, qv_add_sh]

/-- (M1) for matrices. -/
lemma M1m (hB : GIsSkew B) (hM : Markov (ev B)) {k k' : Fin 3} (hk : k' ≠ k)
    (h : Phim (gmutate (.inl k) B) < Phim B) : Phim B < Phim (gmutate (.inl k') B) := by
  rcases (markov_iff B).1 hM with hP | hN
  · rw [Phim_P hP, Phim_N (markovP_gmutate hB hP _), qv_gmutate_P hB hP] at h ⊢
    exact M1v (qv B 0) hk h
  · rw [Phim_N hN, Phim_P (markovN_gmutate hB hN _), qv_gmutate_N hB hN, PhiPv_neg,
      PhiNv_eq (qv B 0)] at h ⊢
    exact M1v (-qv B 0) hk h

/-- (A1) for matrices. -/
lemma A1m (hB : GIsSkew B) (hM : Markov (ev B)) (hq : qv B 0 ≠ 0) :
    Phim (gmutate (.inl (toFin3 (avoidm B))) B) ≠ Phim B := by
  rcases (markov_iff B).1 hM with hP | hN
  · rw [avoidm_P hP, Phim_P hP, Phim_N (markovP_gmutate hB hP _), qv_gmutate_P hB hP]
    exact A1v (qv B 0) (fun h' => hq ((vec_zero_iff _).2 h'))
  · rw [avoidm_N hN, Phim_N hN, Phim_P (markovN_gmutate hB hN _), qv_gmutate_N hB hN,
      PhiPv_neg, PhiNv_eq (qv B 0)]
    refine A1v (-qv B 0) (fun h' => hq ?_)
    have := (vec_zero_iff (-qv B 0)).2 h'
    rw [neg_eq_zero] at this; exact this

/-- (A2) for matrices. -/
lemma A2m (hB : GIsSkew B) (hM : Markov (ev B)) {l : Fin 3}
    (h : Phim (gmutate (.inl l) B) = Phim B) : avoidm (gmutate (.inl l) B) = avoidm B := by
  rcases (markov_iff B).1 hM with hP | hN
  · rw [Phim_P hP, Phim_N (markovP_gmutate hB hP _), qv_gmutate_P hB hP] at h
    rw [avoidm_P hP, avoidm_N (markovP_gmutate hB hP _), qv_gmutate_P hB hP]
    exact A2v (qv B 0) h
  · rw [Phim_N hN, Phim_P (markovN_gmutate hB hN _), qv_gmutate_N hB hN, PhiPv_neg,
      PhiNv_eq (qv B 0)] at h
    rw [avoidm_N hN, avoidm_P (markovN_gmutate hB hN _), qv_gmutate_N hB hN]
    exact A2v (-qv B 0) h

end Matrices

/-! ### The shift of a walk that never meets the f-row -/

section Shift

variable {G : Matrix (Idx 3) (Idx 3) ℤ} {w : List (Fin 3)} {δ : ℤ}

/-- If the f-row vanishes at the mutated vertex at every step, the shift is `0` (by (B4)). -/
theorem delta_zero_of_qk_zero (h : IsGadget 3 G w δ) (hw : 0 < w.length)
    (hz : ∀ t < w.length, qv (sseq G (kseq w hw) t) 0 (kseq w hw t) = 0) : δ = 0 := by
  have hfg : ∀ t ≤ w.length, sseq G (kseq w hw) t (.inr 0) (.inr 1) = G (.inr 0) (.inr 1) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [sseq_succ, fg_gmutate (skew_sseq h.1 _ t), hz t (by omega), corr_zero_left, add_zero,
        ih (by omega)]
  have e := hfg w.length le_rfl
  rw [sseq_len hw h, add_apply, smul_apply, sh01, sh_apply_self, smul_eq_mul, mul_one] at e
  linarith

lemma qv_zero_gmutate {B : Matrix (Idx 3) (Idx 3) ℤ} (hB : GIsSkew B) (hq : qv B 0 = 0)
    (k : Fin 3) : qv (gmutate (.inl k) B) 0 = 0 := by
  funext j
  rw [qv_gmutate hB]
  simp [hq]

/-- If the f-row is zero, the shift is `0`. -/
theorem IsGadget.delta_zero_of_qv_zero (h : IsGadget 3 G w δ) (hq : qv G 0 = 0) : δ = 0 := by
  rcases Nat.eq_zero_or_pos w.length with h0 | hw
  · rw [List.length_eq_zero_iff] at h0; subst h0; exact h.delta_eq_zero_of_nil
  · have hz : ∀ t, qv (sseq G (kseq w hw) t) 0 = 0 := by
      intro t
      induction t with
      | zero => exact hq
      | succ t ih => exact qv_zero_gmutate (skew_sseq h.1 _ t) ih _
    exact delta_zero_of_qk_zero h hw fun t _ => by rw [hz t]; rfl

end Shift

/-! ### The Markov case -/

/-- **A cyclically reduced gadget walk from a Markov block has shift `0`.** -/
theorem IsGadget.markov_zero {G : Matrix (Idx 3) (Idx 3) ℤ} {w : List (Fin 3)} {δ : ℤ}
    (h : IsGadget 3 G w δ) (hw : 0 < w.length) (hred : ∀ t, kseq w hw t ≠ kseq w hw (t + 1))
    (hm : Markov (ev G)) : δ = 0 := by
  by_cases hq : qv G 0 = 0
  · exact h.delta_zero_of_qv_zero hq
  set kk := kseq w hw with hkk
  have hsk : ∀ t, GIsSkew (sseq G kk t) := skew_sseq h.1 kk
  have hMk : ∀ t, Markov (ev (sseq G kk t)) := by
    intro t
    induction t with
    | zero => exact hm
    | succ t ih => exact markov_gmutate (hsk t) ih _
  have hback_eq : ∀ t, gmutate (.inl (kk t)) (sseq G kk (t + 1)) = sseq G kk t := fun t => by
    rw [sseq_succ, gmutate_gmutate]
  have hqt : ∀ t, qv (sseq G kk t) 0 ≠ 0 := by
    intro t
    induction t with
    | zero => exact hq
    | succ t ih =>
      intro h0
      apply ih
      rw [← hback_eq t]
      exact qv_zero_gmutate (hsk (t + 1)) h0 _
  have hconst := seq_const (fun t => Phim (sseq G kk t)) hw
    (pot_per hw h Phim (fun B => Phim_add_sh B δ)) (by
      intro t hlt
      simp only at hlt ⊢
      have := M1m (hsk (t + 1)) (hMk (t + 1)) (hred t) hlt
      rwa [hback_eq t] at this)
  have hpres : ∀ t, Phim (gmutate (.inl (kk t)) (sseq G kk t)) = Phim (sseq G kk t) := by
    intro t
    have e1 := hconst (t + 1); have e0 := hconst t
    simp only at e1 e0
    rw [← sseq_succ, e1, e0]
  have hav : ∀ t, avoidm (sseq G kk t) = avoidm G := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [sseq_succ, A2m (hsk t) (hMk t) (hpres t), ih]
  refine h.two_index3 (toFin3 (avoidm G)) fun hmem => ?_
  obtain ⟨t, ht⟩ := exists_kseq_eq hw hmem
  have := A1m (hsk t) (hMk t) (hqt t)
  rw [hav t, ← ht] at this
  exact this (hpres t)

end GadgetMin
