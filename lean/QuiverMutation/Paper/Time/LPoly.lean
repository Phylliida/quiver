import QuiverMutation.DyadicDecide.RootCert

/-!
# Integer coefficient lists: trimming, pseudo-division, content, Sturm sequences

Computable integer polynomials are coefficient lists (`LP`, `ListPoly.lean`, lowest degree first).

* `trim`: drop trailing zeros; `toPoly (trim l) = toPoly l`, the trimmed length is `natDegree + 1`, its last
  entry the leading coefficient.
* `elim a b = lc(b)·a − lc(a)·X^{deg a − deg b}·b` (one step of pseudo-division), `premF` (pseudo-remainder:
  `lc(b)^k a = Q b + r`, `deg r < deg b`).
* `cont`/`prim`: content and primitive part.
* `nextRem a b`: the next element of the primitive Sturm sequence, `−sgn(lc(b)^k)·prim(prem(a, b))`.
* `pprs f a b`: the primitive pseudo-remainder sequence `a, b, nextRem a b, …` (fuel `f`).
* `hval l N P = 2^{P·deg}·l(N/2^P)` (homogeneous Horner), whose sign is the sign of `l` at `N/2^P`.
-/

namespace QuiverMutation.Paper.LPoly

open Polynomial QuiverMutation.LP

/-! ### Trimming -/

/-- Remove trailing zeros. -/
def trim : List ℤ → List ℤ
  | [] => []
  | a :: l => if trim l = [] ∧ a = 0 then [] else a :: trim l

lemma trim_cons (a : ℤ) (l : List ℤ) :
    trim (a :: l) = if trim l = [] ∧ a = 0 then [] else a :: trim l := rfl

lemma toPoly_trim : ∀ l : List ℤ, toPoly (trim l) = toPoly l
  | [] => rfl
  | a :: l => by
    rw [trim_cons]
    split_ifs with h
    · rw [toPoly_cons, h.2, ← toPoly_trim l, h.1]; simp
    · rw [toPoly_cons, toPoly_cons, toPoly_trim l]

lemma cons_eq_zero {a : ℤ} {p : ℤ[X]} (h : C a + X * p = 0) : a = 0 ∧ p = 0 := by
  have h0 := congrArg (fun q => q.coeff 0) h
  simp only [coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero, coeff_zero] at h0
  subst h0
  rw [C_0, zero_add] at h
  exact ⟨rfl, (mul_eq_zero.1 h).resolve_left X_ne_zero⟩

lemma trim_eq_nil_iff : ∀ l : List ℤ, trim l = [] ↔ toPoly l = 0
  | [] => by simp [trim]
  | a :: l => by
    rw [trim_cons]
    constructor
    · intro h
      split_ifs at h with h'
      · rw [toPoly_cons, h'.2, (trim_eq_nil_iff l).1 h'.1]; simp
    · intro h
      rw [toPoly_cons] at h
      obtain ⟨ha, hl⟩ := cons_eq_zero h
      rw [if_pos ⟨(trim_eq_nil_iff l).2 hl, ha⟩]

lemma getLastD_indep {l : List ℤ} (hl : l ≠ []) (d d' : ℤ) : l.getLastD d = l.getLastD d' := by
  rcases hl' : l.getLast? with _ | x
  · exact absurd (List.getLast?_eq_none_iff.1 hl') hl
  · simp [List.getLastD_eq_getLast?, hl']

lemma getLastD_cons_of_ne {a : ℤ} {l : List ℤ} (hl : l ≠ []) (d : ℤ) :
    (a :: l).getLastD d = l.getLastD 0 := by
  rw [List.getLastD_cons]; exact getLastD_indep hl _ _

lemma trim_last_ne : ∀ l : List ℤ, trim l ≠ [] → (trim l).getLastD 0 ≠ 0
  | [], h => absurd rfl h
  | a :: l, h => by
    rw [trim_cons] at h ⊢
    split_ifs at h ⊢ with h'
    · exact absurd rfl h
    · by_cases hl : trim l = []
      · rw [hl]
        have : a ≠ 0 := fun ha => h' ⟨hl, ha⟩
        simpa using this
      · rw [getLastD_cons_of_ne hl]; exact trim_last_ne l hl

lemma getD_trim : ∀ (l : List ℤ) (k : ℕ), (trim l).getD k 0 = l.getD k 0 := by
  intro l k
  have := congrArg (fun p => p.coeff k) (toPoly_trim l)
  simpa [coeff_toPoly] using this

lemma getD_length_sub_one : ∀ {l : List ℤ}, l ≠ [] → l.getD (l.length - 1) 0 = l.getLastD 0
  | [], h => absurd rfl h
  | [a], _ => rfl
  | a :: b :: l, _ => by
    have := getD_length_sub_one (l := b :: l) (List.cons_ne_nil _ _)
    simp only [List.length_cons, Nat.add_sub_cancel, List.getD_cons_succ] at this ⊢
    rw [getLastD_cons_of_ne (List.cons_ne_nil _ _)]
    simpa using this

/-- The trimmed length is `natDegree + 1`. -/
lemma natDegree_toPoly (l : List ℤ) (h : toPoly l ≠ 0) :
    (toPoly l).natDegree + 1 = (trim l).length := by
  have ht : trim l ≠ [] := fun e => h ((trim_eq_nil_iff l).1 e)
  have hlen : 1 ≤ (trim l).length := List.length_pos_iff.2 ht
  have hc : (toPoly l).coeff ((trim l).length - 1) ≠ 0 := by
    rw [coeff_toPoly, ← getD_trim, getD_length_sub_one ht]; exact trim_last_ne l ht
  have hle : (toPoly l).natDegree ≤ (trim l).length - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_toPoly, ← getD_trim, List.getD_eq_default]; omega
  have := natDegree_eq_of_le_of_coeff_ne_zero hle hc
  omega

/-- The last entry of the trimmed list is the leading coefficient. -/
lemma leadingCoeff_toPoly (l : List ℤ) : (toPoly l).leadingCoeff = (trim l).getLastD 0 := by
  by_cases h : toPoly l = 0
  · rw [h, leadingCoeff_zero, (trim_eq_nil_iff l).2 h]; rfl
  · have hd := natDegree_toPoly l h
    have ht : trim l ≠ [] := fun e => h ((trim_eq_nil_iff l).1 e)
    rw [leadingCoeff, coeff_toPoly, ← getD_trim, show (toPoly l).natDegree = (trim l).length - 1 by omega,
      getD_length_sub_one ht]

lemma trim_trim : ∀ l : List ℤ, trim (trim l) = trim l
  | [] => rfl
  | a :: l => by
    rw [trim_cons]
    split_ifs with h
    · rfl
    · rw [trim_cons, trim_trim l, if_neg h]

lemma length_trim_le : ∀ l : List ℤ, (trim l).length ≤ l.length
  | [] => le_rfl
  | a :: l => by
    rw [trim_cons]; split_ifs
    · exact Nat.zero_le _
    · simpa using length_trim_le l

/-! ### Leading coefficient, degree, pseudo-division -/

/-- The leading coefficient. -/
def lcL (l : List ℤ) : ℤ := (trim l).getLastD 0

/-- The degree (`0` for the zero list). -/
def degL (l : List ℤ) : ℕ := (trim l).length - 1

lemma lcL_eq (l : List ℤ) : lcL l = (toPoly l).leadingCoeff := (leadingCoeff_toPoly l).symm

lemma degL_eq (l : List ℤ) : degL l = (toPoly l).natDegree := by
  by_cases h : toPoly l = 0
  · rw [degL, (trim_eq_nil_iff l).2 h, h]; rfl
  · have := natDegree_toPoly l h; rw [degL]; omega

/-- `X^k · b`. -/
def shiftX (k : ℕ) (b : List ℤ) : List ℤ := List.replicate k 0 ++ b

lemma toPoly_shiftX (k : ℕ) (b : List ℤ) : toPoly (shiftX k b) = X ^ k * toPoly b := by
  induction k with
  | zero => simp [shiftX]
  | succ k ih =>
    simp only [shiftX, List.replicate_succ, List.cons_append, toPoly_cons, map_zero, zero_add] at ih ⊢
    rw [ih]; ring

/-- One step of pseudo-division: `lc(b)·a − lc(a)·X^{deg a − deg b}·b`, trimmed. -/
def elim (a b : List ℤ) : List ℤ :=
  trim (add (scale (lcL b) a) (scale (-(lcL a)) (shiftX (degL a - degL b) b)))

lemma toPoly_elim (a b : List ℤ) : toPoly (elim a b) =
    C (lcL b) * toPoly a - C (lcL a) * (X ^ (degL a - degL b) * toPoly b) := by
  rw [elim, toPoly_trim, toPoly_add, toPoly_scale, toPoly_scale, toPoly_shiftX, map_neg]; ring

/-- The degree drops in an elimination step. -/
lemma elim_lt {a b : List ℤ} (ha : toPoly a ≠ 0) (hb : toPoly b ≠ 0) (hab : degL b ≤ degL a) :
    (trim (elim a b)).length < (trim a).length := by
  set A := toPoly a
  set Bp := toPoly b
  have hlb : lcL b ≠ 0 := by rw [lcL_eq]; exact leadingCoeff_ne_zero.2 hb
  have hla : lcL a ≠ 0 := by rw [lcL_eq]; exact leadingCoeff_ne_zero.2 ha
  set p := C (lcL b) * A
  set q := C (lcL a) * (X ^ (degL a - degL b) * Bp)
  have hp0 : p ≠ 0 := mul_ne_zero (C_ne_zero.2 hlb) ha
  have hdeg : p.degree = q.degree := by
    rw [degree_C_mul hlb, degree_C_mul hla, degree_mul, degree_X_pow, degree_eq_natDegree ha,
      degree_eq_natDegree hb, ← degL_eq, ← degL_eq]
    norm_cast; omega
  have hlc : p.leadingCoeff = q.leadingCoeff := by
    simp only [p, q, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, one_mul, A, Bp, ← lcL_eq]; ring
  have hlt := degree_sub_lt hdeg hp0 hlc
  have he : toPoly (elim a b) = p - q := toPoly_elim a b
  have hA : A.natDegree + 1 = (trim a).length := natDegree_toPoly a ha
  by_cases hz : toPoly (elim a b) = 0
  · rw [(trim_eq_nil_iff _).2 hz]; simp; omega
  · have hE := natDegree_toPoly (elim a b) hz
    rw [← he] at hlt
    have : (toPoly (elim a b)).natDegree < A.natDegree := by
      have h2 : p.degree = A.degree := degree_C_mul hlb
      rw [h2, degree_eq_natDegree ha, degree_eq_natDegree hz] at hlt
      exact_mod_cast hlt
    omega

/-- Pseudo-remainder with fuel: returns `(k, r)` with `lc(b)^k a = Q b + r`. -/
def premF (b : List ℤ) : ℕ → List ℤ → ℕ × List ℤ
  | 0, a => (0, trim a)
  | f + 1, a => if (trim a).length < (trim b).length then (0, trim a) else
      ((premF b f (elim a b)).1 + 1, (premF b f (elim a b)).2)

lemma premF_spec (b : List ℤ) : ∀ (f : ℕ) (a : List ℤ),
    ∃ Q : ℤ[X], C (lcL b) ^ (premF b f a).1 * toPoly a = Q * toPoly b + toPoly (premF b f a).2
  | 0, a => ⟨0, by simp [premF, toPoly_trim]⟩
  | f + 1, a => by
    simp only [premF]
    split_ifs
    · exact ⟨0, by simp [toPoly_trim]⟩
    · obtain ⟨Q, hQ⟩ := premF_spec b f (elim a b)
      refine ⟨Q + C (lcL b) ^ (premF b f (elim a b)).1 * C (lcL a) * X ^ (degL a - degL b), ?_⟩
      rw [toPoly_elim] at hQ
      rw [pow_succ]
      linear_combination hQ

lemma premF_trim (b : List ℤ) : ∀ (f : ℕ) (a : List ℤ), trim (premF b f a).2 = (premF b f a).2
  | 0, a => trim_trim a
  | f + 1, a => by
    simp only [premF]; split_ifs
    · exact trim_trim a
    · exact premF_trim b f _

lemma premF_lt {b : List ℤ} (hb : toPoly b ≠ 0) : ∀ (f : ℕ) (a : List ℤ), (trim a).length ≤ f →
    ((premF b f a).2).length < (trim b).length
  | 0, a, h => by
    have hb' : trim b ≠ [] := fun e => hb ((trim_eq_nil_iff b).1 e)
    have := List.length_pos_iff.2 hb'
    simp [premF]; omega
  | f + 1, a, h => by
    simp only [premF]
    split_ifs with hl
    · exact hl
    · push Not at hl
      have ha : toPoly a ≠ 0 := by
        intro e
        have h1 : trim a = [] := (trim_eq_nil_iff a).2 e
        have h2 : trim b ≠ [] := fun e' => hb ((trim_eq_nil_iff b).1 e')
        rw [h1] at hl
        simp at hl
        exact h2 hl
      have hdeg : degL b ≤ degL a := by unfold degL; omega
      have := elim_lt ha hb hdeg
      exact premF_lt hb f _ (by omega)

/-! ### Content and primitive part -/

/-- The content: the gcd of the coefficients. -/
def cont (l : List ℤ) : ℕ := l.foldr (fun a g => Nat.gcd a.natAbs g) 0

/-- The primitive part. -/
def prim (l : List ℤ) : List ℤ := l.map (· / (cont l : ℤ))

lemma cont_dvd : ∀ (l : List ℤ), ∀ a ∈ l, (cont l : ℤ) ∣ a
  | [], a, h => absurd h (List.not_mem_nil)
  | b :: l, a, h => by
    simp only [cont, List.foldr_cons] at *
    rcases List.mem_cons.1 h with rfl | h
    · exact Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
    · exact (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)).trans (cont_dvd l a h)

lemma toPoly_prim (l : List ℤ) : toPoly l = C (cont l : ℤ) * toPoly (prim l) := by
  rw [prim, ← toPoly_scale]
  congr 1
  rw [scale, List.map_map]
  conv_lhs => rw [← List.map_id l]
  refine List.map_congr_left fun a ha => ?_
  simp only [Function.comp_apply, id]
  exact (Int.mul_ediv_cancel' (cont_dvd l a ha)).symm

lemma cont_eq_zero_iff : ∀ l : List ℤ, cont l = 0 ↔ ∀ a ∈ l, a = 0
  | [] => by simp [cont]
  | b :: l => by
    have ih := cont_eq_zero_iff l
    show Nat.gcd b.natAbs (cont l) = 0 ↔ _
    rw [Nat.gcd_eq_zero_iff, Int.natAbs_eq_zero, ih]
    simp

lemma cont_pos {l : List ℤ} (h : toPoly l ≠ 0) : 0 < cont l := by
  rcases Nat.eq_zero_or_pos (cont l) with h0 | h0
  · exfalso; apply h
    rw [toPoly_prim, h0]; simp
  · exact h0

/-! ### The primitive Sturm sequence -/

/-- The sign of `lc(b)^k`. -/
def sgnPow (c : ℤ) (k : ℕ) : ℤ := if c < 0 ∧ k % 2 = 1 then -1 else 1

lemma sgnPow_mul_pos {c : ℤ} (hc : c ≠ 0) (k : ℕ) : 0 < sgnPow c k * c ^ k := by
  unfold sgnPow
  split_ifs with h
  · obtain ⟨hc', hk⟩ := h
    have : Odd k := Nat.odd_iff.2 hk
    have := this.pow_neg hc'
    linarith
  · push Not at h
    rcases lt_or_gt_of_ne hc with hc' | hc'
    · have : Even k := Nat.even_iff.2 (by have := h hc'; omega)
      simpa using this.pow_pos hc'.ne
    · simpa using pow_pos hc' k

lemma sgnPow_sq (c : ℤ) (k : ℕ) : sgnPow c k * sgnPow c k = 1 := by
  unfold sgnPow; split_ifs <;> norm_num

/-- The next element of the primitive Sturm sequence: `−sgn(lc(b)^k)·prim(r)` where
`lc(b)^k a = Q b + r` is the pseudo-division. -/
def nextRem (a b : List ℤ) : List ℤ :=
  trim (scale (-sgnPow (lcL b) (premF b (trim a).length a).1) (prim (premF b (trim a).length a).2))

/-- The primitive pseudo-remainder (Sturm) sequence `a, b, nextRem a b, …` with fuel. -/
def pprs : ℕ → List ℤ → List ℤ → List (List ℤ)
  | 0, a, _ => [a]
  | f + 1, a, b => if trim b = [] then [a] else a :: pprs f b (nextRem a b)

/-! ### Homogeneous Horner evaluation at `N / 2^P` -/

/-- `hval l N P = Σ_i l_i N^i 2^{P(len - 1 - i)}`. -/
def hval (N : ℤ) (P : ℕ) : List ℤ → ℤ
  | [] => 0
  | c :: l => c * 2 ^ (P * l.length) + N * hval N P l

lemma hval_eq (N : ℤ) (P : ℕ) : ∀ l : List ℤ,
    (hval N P l : ℝ) = (2 : ℝ) ^ (P * (l.length - 1)) * (toPoly l).eval₂ (Int.castRingHom ℝ) ((N : ℝ) / 2 ^ P)
  | [] => by simp [hval]
  | [c] => by
    simp only [hval, List.length_cons, List.length_nil, toPoly_cons, toPoly_nil, mul_zero, add_zero,
      eval₂_C, Nat.sub_self, pow_zero, one_mul, zero_add]
    simp
  | c :: d :: l => by
    have ih := hval_eq N P (d :: l)
    have e1 : hval N P (c :: d :: l) = c * 2 ^ (P * (d :: l).length) + N * hval N P (d :: l) := rfl
    rw [e1]; push_cast; rw [ih]
    simp only [List.length_cons, toPoly_cons, eval₂_add, eval₂_C, eval₂_mul, eval₂_X, Nat.add_sub_cancel]
    have h2 : (2 : ℝ) ^ P ≠ 0 := by positivity
    rw [show P * (l.length + 1) = P * l.length + P by ring, pow_add]
    field_simp
    simp
    ring

end QuiverMutation.Paper.LPoly
