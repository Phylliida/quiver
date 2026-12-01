import QuiverMutation.GadgetMin.TwoIndex

/-!
# Periodic walks and the local-maximum lemma (milestone GM3)

`docs/size-reduction/GADGET-MIN.md`, Lemma 3.1, in a form that avoids cyclic indices.

* `seq_const`: an integer sequence `φ` of period `L > 0` such that every descent `φ(t+2) < φ(t+1)` is
  preceded by a descent `φ(t+1) < φ(t)` is constant. (Lemma 3.1: at a state where some move decreases
  the potential, every other move increases it; the reverse of the incoming move is such another move.)
* `seq_mono_const`: a nondecreasing periodic sequence is constant.
* For a nonempty word `w`: the periodic letters `kseq w hw t = w[t mod |w|]` and the states
  `sseq G kk t` (mutations along `kk`), with `sseq_le` (`sseq G (kseq w hw) t = μ_{w.take t}(G)` for
  `t ≤ |w|`) and, for a gadget equation, `sseq_add_len`: `sseq (t + |w|) = sseq t + δ·sh`.
* `IsGadget.shorten`: if two cyclically consecutive letters of `w` agree, there is a gadget equation
  with the same shift and a word shorter by `2` (rotation + conjugation).
-/

namespace GadgetMin

open QuiverMutation Tang Matrix

/-! ### Integer sequences -/

lemma seq_desc_chain (φ : ℕ → ℤ) (hback : ∀ t, φ (t + 2) < φ (t + 1) → φ (t + 1) < φ t) :
    ∀ m, φ (m + 2) < φ (m + 1) → ∀ j ≤ m, φ (m + 1) < φ j := by
  intro m
  induction m with
  | zero =>
    intro h j hj
    obtain rfl : j = 0 := by omega
    exact hback 0 h
  | succ m ih =>
    intro h j hj
    have h1 : φ (m + 2) < φ (m + 1) := hback (m + 1) h
    rcases Nat.lt_or_ge j (m + 1) with hj' | hj'
    · exact lt_trans h1 (ih h1 j (by omega))
    · obtain rfl : j = m + 1 := by omega
      exact h1

lemma seq_per_mul (φ : ℕ → ℤ) {L : ℕ} (hper : ∀ t, φ (t + L) = φ t) (k t : ℕ) :
    φ (t + k * L) = φ t := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← add_assoc, hper, ih]

/-- **The local-maximum lemma for periodic sequences.** -/
theorem seq_const (φ : ℕ → ℤ) {L : ℕ} (hL : 0 < L) (hper : ∀ t, φ (t + L) = φ t)
    (hback : ∀ t, φ (t + 2) < φ (t + 1) → φ (t + 1) < φ t) : ∀ t, φ t = φ 0 := by
  have hnd : ∀ t, φ (t + 1) ≤ φ (t + 2) := by
    intro t
    by_contra hc
    push Not at hc
    have h' : φ (t + L + 2) < φ (t + L + 1) := by
      rw [show t + L + 2 = (t + 2) + L by omega, show t + L + 1 = (t + 1) + L by omega, hper, hper]
      exact hc
    have := seq_desc_chain φ hback (t + L) h' (t + 1) (by omega)
    rw [show t + L + 1 = (t + 1) + L by omega, hper] at this
    exact lt_irrefl _ this
  have hmono : ∀ a b, a ≤ b → φ (a + 1) ≤ φ (b + 1) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact ih.trans (hnd b)
  have h1 : ∀ t, φ (t + 1) = φ 1 := by
    intro t
    refine le_antisymm ?_ (hmono 0 t (Nat.zero_le _))
    have hle : t ≤ (t + 1) * L := by nlinarith
    calc φ (t + 1) ≤ φ ((t + 1) * L + 1) := hmono t _ hle
      _ = φ (1 + (t + 1) * L) := by rw [add_comm]
      _ = φ 1 := seq_per_mul φ hper _ _
  intro t
  rcases t with _ | t
  · rfl
  · rw [h1 t]
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have := hper 0
    rw [zero_add, h1 L'] at this
    exact this

/-- A nondecreasing periodic sequence is constant. -/
theorem seq_mono_const (φ : ℕ → ℤ) {L : ℕ} (hL : 0 < L) (hper : ∀ t, φ (t + L) = φ t)
    (hmono : ∀ t, φ t ≤ φ (t + 1)) : ∀ t, φ (t + 1) = φ t := by
  have hm : ∀ a b, a ≤ b → φ a ≤ φ b := fun a b hab => by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact ih.trans (hmono b)
  intro t
  refine le_antisymm ?_ (hmono t)
  calc φ (t + 1) ≤ φ (t + L) := hm _ _ (by omega)
    _ = φ t := hper t

/-! ### The walk of a word -/

variable {n : ℕ}

/-- The periodic letter sequence of a nonempty word. -/
def kseq (w : List (Fin n)) (hw : 0 < w.length) (t : ℕ) : Fin n :=
  w.get ⟨t % w.length, Nat.mod_lt _ hw⟩

/-- The states along a letter sequence. -/
def sseq (G : Matrix (Idx n) (Idx n) ℤ) (kk : ℕ → Fin n) : ℕ → Matrix (Idx n) (Idx n) ℤ
  | 0 => G
  | t + 1 => gmutate (.inl (kk t)) (sseq G kk t)

lemma sseq_succ (G : Matrix (Idx n) (Idx n) ℤ) (kk : ℕ → Fin n) (t : ℕ) :
    sseq G kk (t + 1) = gmutate (.inl (kk t)) (sseq G kk t) := rfl

lemma skew_sseq {G : Matrix (Idx n) (Idx n) ℤ} (hG : GIsSkew G) (kk : ℕ → Fin n) (t : ℕ) :
    GIsSkew (sseq G kk t) := by
  induction t with
  | zero => exact hG
  | succ t ih => exact ih.gmutate _

lemma even_sseq {G : Matrix (Idx n) (Idx n) ℤ} (hE : ∀ a b, Even (G (.inl a) (.inl b)))
    (kk : ℕ → Fin n) (t : ℕ) : ∀ a b, Even (sseq G kk t (.inl a) (.inl b)) := by
  induction t with
  | zero => exact hE
  | succ t ih => exact even_gmutate ih _

variable {w : List (Fin n)} (hw : 0 < w.length)

lemma kseq_of_lt {t : ℕ} (ht : t < w.length) : kseq w hw t = w[t] := by
  simp [kseq, Nat.mod_eq_of_lt ht]

lemma kseq_add_len (t : ℕ) : kseq w hw (t + w.length) = kseq w hw t := by
  simp [kseq, Nat.add_mod_right]

lemma sseq_le (G : Matrix (Idx n) (Idx n) ℤ) {t : ℕ} (ht : t ≤ w.length) :
    sseq G (kseq w hw) t = gmutateSeq ((w.take t).map .inl) G := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sseq_succ, ih (by omega), List.take_add_one, List.getElem?_eq_getElem (by omega),
      Option.toList_some, List.map_append, gmutateSeq_append, kseq_of_lt hw (by omega)]
    rfl

variable {G : Matrix (Idx n) (Idx n) ℤ} {δ : ℤ}

lemma sseq_len (h : IsGadget n G w δ) : sseq G (kseq w hw) w.length = G + δ • sh01 n := by
  rw [sseq_le hw G le_rfl, List.take_length]; exact h.2.2

lemma sseq_add_len (h : IsGadget n G w δ) (t : ℕ) :
    sseq G (kseq w hw) (t + w.length) = sseq G (kseq w hw) t + δ • sh01 n := by
  induction t with
  | zero => rw [zero_add, sseq_len hw h]; rfl
  | succ t ih =>
    rw [show t + 1 + w.length = (t + w.length) + 1 by omega, sseq_succ, ih, kseq_add_len,
      sh01, gmutate_add_sh Sum.inl_ne_inr Sum.inl_ne_inr]
    rfl

/-- A potential that ignores the entry `(f, g)` is periodic along the walk. -/
lemma pot_per (h : IsGadget n G w δ) (Φ : Matrix (Idx n) (Idx n) ℤ → ℤ)
    (hΦ : ∀ B : Matrix (Idx n) (Idx n) ℤ, Φ (B + δ • sh01 n) = Φ B) (t : ℕ) :
    Φ (sseq G (kseq w hw) (t + w.length)) = Φ (sseq G (kseq w hw) t) := by
  rw [sseq_add_len hw h, hΦ]

/-- The letters of the walk are the letters of the word. -/
lemma kseq_mem (t : ℕ) : kseq w hw t ∈ w := List.get_mem _ _

lemma exists_kseq_eq {a : Fin n} (ha : a ∈ w) : ∃ t, kseq w hw t = a := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 ha
  exact ⟨i, by rw [← hi]; simp [kseq, Nat.mod_eq_of_lt i.2]⟩

/-- **Shortening.** If two cyclically consecutive letters agree, the shift is realised by a word
shorter by `2`. -/
theorem IsGadget.shorten (h : IsGadget n G w δ) (hL : 2 ≤ w.length) (t : ℕ)
    (ht : kseq w hw t = kseq w hw (t + 1)) :
    ∃ (G' : Matrix (Idx n) (Idx n) ℤ) (w' : List (Fin n)), w'.length + 2 = w.length ∧
      IsGadget n G' w' δ := by
  have hi : t % w.length < w.length := Nat.mod_lt _ hw
  by_cases hin : t % w.length + 1 < w.length
  · have hk1 : (t + 1) % w.length = t % w.length + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < w.length by omega), Nat.mod_eq_of_lt hin]
    have heq : w[t % w.length] = w[t % w.length + 1] := by
      have := ht; simp only [kseq, List.get_eq_getElem, hk1] at this; exact this
    have hdec : w = w.take (t % w.length) ++
        w[t % w.length] :: w[t % w.length + 1] :: w.drop (t % w.length + 2) := by
      conv_lhs => rw [← List.take_append_drop (t % w.length) w]
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
    rw [hdec, heq] at h
    refine ⟨G, w.take (t % w.length) ++ w.drop (t % w.length + 2), ?_, h.cancel⟩
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  · have hiL : t % w.length = w.length - 1 := by omega
    have hk1 : (t + 1) % w.length = 0 := by
      rw [Nat.add_mod, hiL, Nat.mod_eq_of_lt (show 1 < w.length by omega),
        Nat.sub_add_cancel (by omega), Nat.mod_self]
    have ht' : w[w.length - 1] = w[0] := by
      have := ht; simp only [kseq, List.get_eq_getElem, hk1, hiL] at this; exact this
    obtain ⟨a, y, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hw)
    have hy : y ≠ [] := by rintro rfl; simp at hL
    have hlast : y.getLast hy = a := by
      rw [List.getLast_eq_getElem]
      have hpos : y.length ≠ 0 := (List.length_pos_of_ne_nil hy).ne'
      simp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons, hpos, dite_false,
        dite_true] at ht'
      exact ht'
    have hdec : a :: y = a :: (y.dropLast ++ [a]) := by
      conv_lhs => rw [← List.dropLast_append_getLast hy, hlast]
    rw [hdec] at h
    refine ⟨gmutate (.inl a) G, y.dropLast, ?_, h.conj⟩
    simp only [List.length_dropLast, List.length_cons]
    have : 0 < y.length := List.length_pos_of_ne_nil hy
    omega

end GadgetMin
