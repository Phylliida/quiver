import QuiverMutation.SkewUG.RootsG

/-!
# Words of simple reflections and reflections in real roots (SKEWUG, M4)

For `SGCM C e`:
* `rrW C l x`: apply the simple reflections of the word `l` (`rrW [i₁,…,i_k] = r_{i₁} ∘ ⋯ ∘ r_{i_k}`); linear,
  an isometry of `Q_E`, inverted by the reversed word;
* `IsRR.exists_word`: every real root is `rrW l (e_i)`; `IsRR.app`, `IsRR.neg`;
* `cop v x = Q_E(v,x) / (Q_E(v,v)/2)` (the coroot pairing `⟨v^∨, x⟩`), `sv v x = x - ⟨v^∨, x⟩ v`;
  **`IsRR.refl_root`**: the reflection in a real root maps real roots to real roots;
* null vectors (`C δ = 0`) are fixed by every word.
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Finset UGFinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℤ} {e : ι → ℤ}

/-- Apply a word of simple reflections. -/
def rrW (C : Matrix ι ι ℤ) (l : List ι) (x : ι → ℤ) : ι → ℤ := l.foldr (rr C) x

@[simp] lemma rrW_nil (x : ι → ℤ) : rrW C [] x = x := rfl

@[simp] lemma rrW_cons (i : ι) (l : List ι) (x : ι → ℤ) : rrW C (i :: l) x = rr C i (rrW C l x) := rfl

lemma rrW_append (l l' : List ι) (x : ι → ℤ) : rrW C (l ++ l') x = rrW C l (rrW C l' x) := by
  simp [rrW, List.foldr_append]

lemma rrW_reverse (h : SGCM C e) (l : List ι) (x : ι → ℤ) : rrW C l.reverse (rrW C l x) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [List.reverse_cons, rrW_append, rrW_cons]
    simp only [rrW_cons, rrW_nil]
    rw [rr_rr h, ih]

lemma rrW_reverse' (h : SGCM C e) (l : List ι) (x : ι → ℤ) : rrW C l (rrW C l.reverse x) = x := by
  have := rrW_reverse h l.reverse x
  rwa [List.reverse_reverse] at this

lemma rrW_add (l : List ι) (x y : ι → ℤ) : rrW C l (x + y) = rrW C l x + rrW C l y := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [rrW_cons, ih, rr_add]

lemma rrW_smul (l : List ι) (c : ℤ) (x : ι → ℤ) : rrW C l (c • x) = c • rrW C l x := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [rrW_cons, ih, rr_smul]

lemma rrW_neg (l : List ι) (x : ι → ℤ) : rrW C l (-x) = -rrW C l x := by
  have := rrW_smul (C := C) l (-1) x
  simpa using this

lemma rrW_sub (l : List ι) (x y : ι → ℤ) : rrW C l (x - y) = rrW C l x - rrW C l y := by
  rw [sub_eq_add_neg, rrW_add, rrW_neg, ← sub_eq_add_neg]

lemma Q_rrW (h : SGCM C e) (l : List ι) (x y : ι → ℤ) :
    Q (DA C e) (rrW C l x) (rrW C l y) = Q (DA C e) x y := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [rrW_cons, Q_rr h, ih]

lemma Q_rrW_left (h : SGCM C e) (l : List ι) (x y : ι → ℤ) :
    Q (DA C e) (rrW C l x) y = Q (DA C e) x (rrW C l.reverse y) := by
  conv_lhs => rw [← rrW_reverse' h l y]
  rw [Q_rrW h]

/-- Null vectors are fixed by simple reflections. -/
lemma rr_null {δ : ι → ℤ} (hδ : ∀ i, ∑ j, C i j * δ j = 0) (i : ι) : rr C i δ = δ := by
  simp [rr, hδ i]

lemma rrW_null {δ : ι → ℤ} (hδ : ∀ i, ∑ j, C i j * δ j = 0) (l : List ι) : rrW C l δ = δ := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [rrW_cons, ih, rr_null hδ]

lemma IsRR.app {v : ι → ℤ} (hv : IsRR C v) (l : List ι) : IsRR C (rrW C l v) := by
  induction l with
  | nil => exact hv
  | cons i l ih => exact IsRR.refl i ih

lemma IsRR.of_rrW (h : SGCM C e) {v : ι → ℤ} (l : List ι) (hv : IsRR C (rrW C l v)) : IsRR C v := by
  have := hv.app l.reverse
  rwa [rrW_reverse h] at this

lemma IsRR.exists_word {v : ι → ℤ} (hv : IsRR C v) : ∃ l i, v = rrW C l (UGFinite.e i) := by
  induction hv with
  | simple i => exact ⟨[], i, rfl⟩
  | refl j _ ih =>
    obtain ⟨l, i, rfl⟩ := ih
    exact ⟨j :: l, i, rfl⟩

lemma IsRR.neg (h : SGCM C e) {v : ι → ℤ} (hv : IsRR C v) : IsRR C (-v) := by
  obtain ⟨l, i, rfl⟩ := hv.exists_word
  rw [← rrW_neg, ← rr_e h]
  exact (IsRR.refl i (IsRR.simple i)).app l

/-! ### Reflections in real roots -/

/-- The coroot pairing `⟨v^∨, x⟩ = Q_E(v,x) / (Q_E(v,v)/2)`. -/
def cop (C : Matrix ι ι ℤ) (e : ι → ℤ) (v x : ι → ℤ) : ℤ := Q (DA C e) v x / (Q (DA C e) v v / 2)

/-- The reflection in `v`: `x ↦ x - ⟨v^∨, x⟩ v`. -/
def sv (C : Matrix ι ι ℤ) (e : ι → ℤ) (v x : ι → ℤ) : ι → ℤ := x - cop C e v x • v

/-- For a real root `v` (`Q(v,v) = 2 d`), `Q(v, x) = ⟨v^∨, x⟩ d`. -/
lemma cop_spec (h : SGCM C e) {v : ι → ℤ} (hv : IsRR C v) (x : ι → ℤ) :
    Q (DA C e) v x = cop C e v x * (Q (DA C e) v v / 2) := by
  obtain ⟨k, hk1, hk2⟩ := hv.len h
  have hd : Q (DA C e) v v / 2 = e k := by rw [hk1]; omega
  unfold cop
  rw [hd]
  exact (Int.ediv_mul_cancel (hk2 x)).symm

lemma half_pos (h : SGCM C e) {v : ι → ℤ} (hv : IsRR C v) : 0 < Q (DA C e) v v / 2 := by
  obtain ⟨k, hk1, -⟩ := hv.len h
  have := h.pos k
  rw [hk1]; omega

lemma cop_self (h : SGCM C e) {v : ι → ℤ} (hv : IsRR C v) : cop C e v v = 2 := by
  have h1 := cop_spec h hv v
  have h2 := half_pos h hv
  obtain ⟨k, hk1, -⟩ := hv.len h
  have : Q (DA C e) v v = 2 * (Q (DA C e) v v / 2) := by rw [hk1]; omega
  have : cop C e v v * (Q (DA C e) v v / 2) = 2 * (Q (DA C e) v v / 2) := by linarith
  exact mul_right_cancel₀ h2.ne' this

/-- `cop` of a real root `rrW l (e i)` against `x` is the `i`-th coordinate of `C (rrW l⁻¹ x)`. -/
lemma cop_word (h : SGCM C e) (l : List ι) (i : ι) (x : ι → ℤ) :
    cop C e (rrW C l (UGFinite.e i)) x = ∑ k, C i k * rrW C l.reverse x k := by
  unfold cop
  rw [Q_rrW h, Q_e_e' h, Q_rrW_left h, Q_e_left']
  have hp := h.pos i
  rw [show 2 * e i / 2 = e i by omega]
  exact Int.mul_ediv_cancel_left _ hp.ne'

lemma sv_word (h : SGCM C e) (l : List ι) (i : ι) (x : ι → ℤ) :
    sv C e (rrW C l (UGFinite.e i)) x = rrW C l (rr C i (rrW C l.reverse x)) := by
  unfold sv
  rw [cop_word h, rr, rrW_sub, rrW_reverse' h, rrW_smul]

/-- **Reflections in real roots preserve real roots.** -/
theorem IsRR.refl_root (h : SGCM C e) {v x : ι → ℤ} (hv : IsRR C v) (hx : IsRR C x) :
    IsRR C (sv C e v x) := by
  obtain ⟨l, i, rfl⟩ := hv.exists_word
  rw [sv_word h]
  exact (IsRR.refl i (hx.app l.reverse)).app l

lemma Q_sv (h : SGCM C e) {v : ι → ℤ} (hv : IsRR C v) (x y : ι → ℤ) :
    Q (DA C e) (sv C e v x) (sv C e v y) = Q (DA C e) x y := by
  obtain ⟨l, i, rfl⟩ := hv.exists_word
  rw [sv_word h, sv_word h, Q_rrW h, Q_rr h, Q_rrW h]

end SkewUG

end QuiverMutation
