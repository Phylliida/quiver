import QuiverMutation.ST.HurwitzBasic

/-!
# Words in the simple reflections and presentations of root sequences (milestone M8, part 2)

Word-level Coxeter facts in the matrix Weyl group, enough for Igusa–Schiffler's proof of Hurwitz
transitivity ([IS, §1.3–1.4]). Words are lists of letters `Fin n`; `Kac.prod S u` is the product
`s_{u_0} ⋯ s_{u_{k-1}}` (`QuiverMutation.Kac`). We never need reduced words: [IS] use lengths of
reduced expressions only to run a descent, and lengths of *chosen* words serve equally well.

* `prod_mul_prod_reverse`: `u⁻¹ = reverse u`;
* `reflMat_prod_mul`: `s_{u v} u = u s_v` (conjugation);
* `exists_signChange`: if a word `x` sends a positive real root `v` to a non-positive vector, then
  `x = A ++ s :: C` with `C v = e_s` (the "first sign change"; replaces the exchange condition);
* `prod_ne_one_of_nodup`: a product of distinct simple reflections is not `1`;
* presentations: a list `P` of pairs `(w_t, j_t)` presents the roots
  `β_t = (w_0 j_0 ⋯ w_{t-1} j_{t-1} w_t) e_{j_t}` (`presRoots`). **Lemma A** (`lprod_presRoots`):
  `s_{β_0} ⋯ s_{β_{m-1}} · (w_0 j_0 ⋯ w_{m-1} j_{m-1}) = w_0 w_1 ⋯ w_{m-1}`. This packages the
  identities `g_i = s_{β_{i-1}} g_{i-1} w_i` and `g_m s_{j_m} = C w_1 ⋯ w_m` of [IS, §1.4].
-/

namespace QuiverMutation.ST

open Matrix

variable {n : ℕ}

/-! ### Words -/

section Words

variable {S : Mat n}

lemma isRealRoot_prod_mulVec (u : List (Fin n)) {v : Vec n} (hv : IsRealRoot S v) :
    IsRealRoot S (Kac.prod S u *ᵥ v) := by
  induction u with
  | nil => simpa [Kac.prod_nil] using hv
  | cons a u ih => rw [Kac.prod_cons, ← mulVec_mulVec]; exact ih.reflect a

/-- Every real root is `u e_j` for a word `u`. -/
lemma exists_word_of_isRealRoot {v : Vec n} (hv : IsRealRoot S v) :
    ∃ (u : List (Fin n)) (j : Fin n), v = Kac.prod S u *ᵥ simple j := by
  induction hv with
  | simple i => exact ⟨[], i, by simp [Kac.prod_nil]⟩
  | reflect j _ ih =>
    obtain ⟨u, i, rfl⟩ := ih
    exact ⟨j :: u, i, by rw [Kac.prod_cons, ← mulVec_mulVec]; rfl⟩

variable (hS : IsCartanLike S)
include hS

lemma prod_mul_prod_reverse (u : List (Fin n)) : Kac.prod S u * Kac.prod S u.reverse = 1 := by
  induction u with
  | nil => simp [Kac.prod_nil]
  | cons a u ih =>
    rw [List.reverse_cons, Kac.prod_concat, Kac.prod_cons, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Kac.prod S u), ih, Matrix.one_mul, Kac.r_mul_r hS]

lemma prod_reverse_mul_prod (u : List (Fin n)) : Kac.prod S u.reverse * Kac.prod S u = 1 := by
  simpa using prod_mul_prod_reverse hS u.reverse

lemma prod_cancel_right (u : List (Fin n)) {A B : Mat n}
    (h : A * Kac.prod S u = B * Kac.prod S u) : A = B := by
  have := congrArg (· * Kac.prod S u.reverse) h
  simpa only [Matrix.mul_assoc, prod_mul_prod_reverse hS, Matrix.mul_one] using this

lemma prod_cancel_left (u : List (Fin n)) {A B : Mat n}
    (h : Kac.prod S u * A = Kac.prod S u * B) : A = B := by
  have := congrArg (Kac.prod S u.reverse * ·) h
  simpa only [← Matrix.mul_assoc, prod_reverse_mul_prod hS, Matrix.one_mul] using this

lemma prod_reverse_mulVec {u : List (Fin n)} {v w : Vec n} (h : Kac.prod S u *ᵥ v = w) :
    v = Kac.prod S u.reverse *ᵥ w := by
  rw [← h, mulVec_mulVec, prod_reverse_mul_prod hS, one_mulVec]

/-- Conjugation by a word: `s_{u v} u = u s_v`. -/
lemma reflMat_prod_mul (u : List (Fin n)) (v : Vec n) :
    reflMat S (Kac.prod S u *ᵥ v) * Kac.prod S u = Kac.prod S u * reflMat S v := by
  induction u with
  | nil => simp [Kac.prod_nil]
  | cons a u ih =>
    rw [Kac.prod_cons, ← mulVec_mulVec, ← Kac.r_mul_reflMat_mul_r hS, Matrix.mul_assoc _ (Kac.r S a),
      ← Matrix.mul_assoc (Kac.r S a) (Kac.r S a), Kac.r_mul_r hS, Matrix.one_mul,
      Matrix.mul_assoc, ih, ← Matrix.mul_assoc]

omit hS in
lemma prod_mulVec_apply_of_not_mem (a : Fin n) :
    ∀ (u : List (Fin n)), a ∉ u → ∀ x : Vec n, (Kac.prod S u *ᵥ x) a = x a
  | [], _, x => by simp [Kac.prod_nil]
  | b :: u, h, x => by
    have hb : b ≠ a := fun e => h (by simp [e])
    have hu : a ∉ u := fun e => h (by simp [e])
    rw [Kac.prod_cons, ← mulVec_mulVec, Kac.r_mulVec]
    simp [simple, Ne.symm hb, prod_mulVec_apply_of_not_mem a u hu x]

/-- A product of distinct simple reflections is not the identity ([IS, proof of Cor 1.9]). -/
lemma prod_ne_one_of_nodup {u : List (Fin n)} (hu : u.Nodup) (hne : u ≠ []) :
    Kac.prod S u ≠ 1 := by
  intro h1
  obtain ⟨u0, a, rfl⟩ : ∃ u0 a, u = u0 ++ [a] := ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
  have ha : a ∉ u0 := by
    rw [List.nodup_append] at hu
    intro h; exact hu.2.2 a h a (by simp) rfl
  have key := congrFun (congrArg (· *ᵥ simple a) h1) a
  simp only [Kac.prod_concat, ← mulVec_mulVec, one_mulVec] at key
  rw [prod_mulVec_apply_of_not_mem a u0 ha, Kac.r_mulVec] at key
  simp [simple] at key
  linarith [hS.diag a]

end Words

/-! ### The first sign change -/

/-- If the word `x` sends the positive real root `v` to a vector that is not `≥ 0`, then
`x = A ++ s :: C` with `C v = e_s`. -/
theorem exists_signChange {B : Mat n} (hB : IsSkew B) :
    ∀ (x : List (Fin n)) {v : Vec n}, IsRealRoot (cartan B) v → Nonneg v →
      ¬ Nonneg (Kac.prod (cartan B) x *ᵥ v) →
      ∃ (A : List (Fin n)) (s : Fin n) (C : List (Fin n)),
        x = A ++ s :: C ∧ Kac.prod (cartan B) C *ᵥ v = simple s
  | [], v, _, hv, hneg => absurd (by simpa [Kac.prod_nil] using hv) hneg
  | y :: x, v, hr, hv, hneg => by
    by_cases h : Nonneg (Kac.prod (cartan B) x *ᵥ v)
    · refine ⟨[], y, x, rfl, ?_⟩
      by_contra hne
      apply hneg
      rw [Kac.prod_cons, ← mulVec_mulVec]
      exact reflSimple_nonneg_of_ne hB (isRealRoot_prod_mulVec x hr) h hne
    · obtain ⟨A, s, C, rfl, hC⟩ := exists_signChange hB x hr hv h
      exact ⟨y :: A, s, C, rfl, hC⟩

/-! ### Locating a letter in a concatenation -/

lemma flatten_eq_append_cons {α : Type*} :
    ∀ (L : List (List α)) (A C : List α) (s : α), L.flatten = A ++ s :: C →
      ∃ (L1 : List (List α)) (x : List α) (L2 : List (List α)) (a b : List α),
        L = L1 ++ x :: L2 ∧ x = a ++ s :: b ∧ A = L1.flatten ++ a ∧ C = b ++ L2.flatten
  | [], A, C, s, h => by simp at h
  | x :: L, A, C, s, h => by
    rw [List.flatten_cons] at h
    rcases List.append_eq_append_iff.1 h with ⟨a', hA, h2⟩ | ⟨c', hx, h2⟩
    · obtain ⟨L1, y, L2, a, b, rfl, rfl, rfl, rfl⟩ := flatten_eq_append_cons L a' C s h2
      exact ⟨x :: L1, _, L2, a, b, rfl, rfl, by simp [hA], rfl⟩
    · cases c' with
      | nil =>
        obtain ⟨L1, y, L2, a, b, rfl, rfl, hA, rfl⟩ :=
          flatten_eq_append_cons L [] C s (by simpa using h2.symm)
        refine ⟨x :: L1, _, L2, a, b, rfl, rfl, ?_, rfl⟩
        simp only [List.flatten_cons, List.append_assoc, ← hA, List.append_nil]
        simpa using hx.symm
      | cons s' c'' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        exact ⟨[], x, L, A, c'', rfl, hx, by simp, rfl⟩

/-! ### Presentations of root sequences -/

/-- The word `w_0 j_0 w_1 j_1 ⋯` of a presentation. -/
def fullWord (P : List (List (Fin n) × Fin n)) : List (Fin n) :=
  (P.map fun e => e.1 ++ [e.2]).flatten

/-- The gaps `w_0 w_1 ⋯` of a presentation. -/
def gaps (P : List (List (Fin n) × Fin n)) : List (Fin n) := (P.map Prod.fst).flatten

/-- The roots presented by `P` after the prefix word `u`: `(u w_0) e_{j_0}`,
`(u w_0 j_0 w_1) e_{j_1}`, … -/
def presRoots (S : Mat n) : List (Fin n) → List (List (Fin n) × Fin n) → List (Vec n)
  | _, [] => []
  | u, (w, j) :: P => (Kac.prod S (u ++ w) *ᵥ simple j) :: presRoots S (u ++ w ++ [j]) P

section Pres

variable {S : Mat n}

@[simp] lemma fullWord_nil : fullWord ([] : List (List (Fin n) × Fin n)) = [] := rfl
@[simp] lemma fullWord_cons (w : List (Fin n)) (j : Fin n) (P : List (List (Fin n) × Fin n)) :
    fullWord ((w, j) :: P) = w ++ j :: fullWord P := by simp [fullWord]
lemma fullWord_append (P Q : List (List (Fin n) × Fin n)) :
    fullWord (P ++ Q) = fullWord P ++ fullWord Q := by simp [fullWord]
@[simp] lemma gaps_nil : gaps ([] : List (List (Fin n) × Fin n)) = [] := rfl
@[simp] lemma gaps_cons (w : List (Fin n)) (j : Fin n) (P : List (List (Fin n) × Fin n)) :
    gaps ((w, j) :: P) = w ++ gaps P := by simp [gaps]
lemma gaps_append (P Q : List (List (Fin n) × Fin n)) : gaps (P ++ Q) = gaps P ++ gaps Q := by
  simp [gaps]

@[simp] lemma presRoots_nil (u : List (Fin n)) : presRoots S u [] = [] := rfl
@[simp] lemma presRoots_cons (u w : List (Fin n)) (j : Fin n) (P : List (List (Fin n) × Fin n)) :
    presRoots S u ((w, j) :: P) = (Kac.prod S (u ++ w) *ᵥ simple j) :: presRoots S (u ++ w ++ [j]) P :=
  rfl

@[simp] lemma length_presRoots (u : List (Fin n)) (P : List (List (Fin n) × Fin n)) :
    (presRoots S u P).length = P.length := by
  induction P generalizing u with
  | nil => rfl
  | cons e P ih => obtain ⟨w, j⟩ := e; simp [ih]

lemma presRoots_append (u : List (Fin n)) (P Q : List (List (Fin n) × Fin n)) :
    presRoots S u (P ++ Q) = presRoots S u P ++ presRoots S (u ++ fullWord P) Q := by
  induction P generalizing u with
  | nil => simp
  | cons e P ih => obtain ⟨w, j⟩ := e; simp [ih, List.append_assoc]

lemma presRoots_dropLast (u : List (Fin n)) (P : List (List (Fin n) × Fin n)) :
    presRoots S u P.dropLast = (presRoots S u P).dropLast := by
  rcases List.eq_nil_or_concat P with rfl | ⟨P', e, rfl⟩
  · rfl
  · obtain ⟨w, j⟩ := e
    rw [List.concat_eq_append, List.dropLast_concat, presRoots_append, presRoots_cons, presRoots_nil,
      List.dropLast_concat]

lemma gaps_sublist_fullWord (P : List (List (Fin n) × Fin n)) : List.Sublist (gaps P) (fullWord P) := by
  induction P with
  | nil => exact List.Sublist.slnil
  | cons e P ih =>
    obtain ⟨w, j⟩ := e
    simp only [gaps_cons, fullWord_cons]
    exact (ih.cons j).append_left w

lemma isRealRoot_presRoots (u : List (Fin n)) (P : List (List (Fin n) × Fin n)) :
    ∀ x ∈ presRoots S u P, IsRealRoot S x := by
  induction P generalizing u with
  | nil => simp
  | cons e P ih =>
    obtain ⟨w, j⟩ := e
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact isRealRoot_prod_mulVec _ (.simple j)
    · exact ih _ x hx

/-- A letter of `gaps P` lies in one of the gaps. -/
lemma gaps_eq_append_cons {P : List (List (Fin n) × Fin n)} {A C : List (Fin n)} {s : Fin n}
    (h : gaps P = A ++ s :: C) :
    ∃ P1 w j P2 a b, P = P1 ++ (w, j) :: P2 ∧ w = a ++ s :: b ∧ A = gaps P1 ++ a ∧
      C = b ++ gaps P2 := by
  obtain ⟨L1, x, L2, a, b, hL, rfl, rfl, rfl⟩ := flatten_eq_append_cons _ A C s h
  obtain ⟨P1, P', rfl, rfl, h2⟩ := List.map_eq_append_iff.1 hL
  obtain ⟨⟨w, j⟩, P2, rfl, hw, rfl⟩ := List.map_eq_cons_iff.1 h2
  exact ⟨P1, w, j, P2, a, b, rfl, hw, rfl, rfl⟩

/-- A letter of `fullWord P` lies in a gap or is one of the letters `j_t`. -/
lemma fullWord_eq_append_cons {P : List (List (Fin n) × Fin n)} {A C : List (Fin n)} {s : Fin n}
    (h : fullWord P = A ++ s :: C) :
    ∃ P1 w j P2, P = P1 ++ (w, j) :: P2 ∧
      ((∃ a b, w = a ++ s :: b ∧ A = fullWord P1 ++ a) ∨ (s = j ∧ A = fullWord P1 ++ w)) := by
  obtain ⟨L1, x, L2, a, b, hL, hx, rfl, -⟩ := flatten_eq_append_cons _ A C s h
  obtain ⟨P1, P', rfl, rfl, h2⟩ := List.map_eq_append_iff.1 hL
  obtain ⟨⟨w, j⟩, P2, rfl, hw, rfl⟩ := List.map_eq_cons_iff.1 h2
  refine ⟨P1, w, j, P2, rfl, ?_⟩
  simp only at hw
  rw [hx] at hw
  rcases List.eq_nil_or_concat b with rfl | ⟨b', y, rfl⟩
  · right
    have := List.append_inj' hw rfl
    simp only [List.cons.injEq, and_true] at this
    exact ⟨this.2.symm, by rw [this.1]; rfl⟩
  · left
    refine ⟨a, b', ?_, rfl⟩
    have : w ++ [j] = (a ++ s :: b') ++ [y] := by rw [hw]; simp
    exact (List.append_inj' this rfl).1

variable (hS : IsCartanLike S)
include hS

/-- **Lemma A.** `s_{β_0} ⋯ s_{β_{m-1}} · (u w_0 j_0 ⋯ w_{m-1} j_{m-1}) = u w_0 ⋯ w_{m-1}`. -/
theorem lprod_presRoots (u : List (Fin n)) (P : List (List (Fin n) × Fin n)) :
    lprod S (presRoots S u P) * Kac.prod S (u ++ fullWord P) = Kac.prod S (u ++ gaps P) := by
  induction P generalizing u with
  | nil => simp
  | cons e P ih =>
    obtain ⟨w, j⟩ := e
    have e1 : u ++ fullWord ((w, j) :: P) = (u ++ w ++ [j]) ++ fullWord P := by simp
    have e3 : Kac.prod S (u ++ w ++ [j] ++ gaps P) =
        Kac.prod S (u ++ w) * (Kac.r S j * Kac.prod S (gaps P)) := by
      rw [Kac.prod_append, Kac.prod_concat, Matrix.mul_assoc]
    rw [presRoots_cons, lprod_cons, e1, Matrix.mul_assoc, ih, e3, ← Matrix.mul_assoc,
      reflMat_prod_mul hS, Matrix.mul_assoc, ← Matrix.mul_assoc (reflMat S (simple j)),
      show reflMat S (simple j) * Kac.r S j = 1 from Kac.r_mul_r hS j, Matrix.one_mul, gaps_cons,
      ← List.append_assoc, Kac.prod_append, Kac.prod_append, Kac.prod_append]

/-- Every list of real roots is presented by some `P`, after any prefix word `u`. -/
lemma exists_presRoots (u : List (Fin n)) {l : List (Vec n)} (hl : ∀ x ∈ l, IsRealRoot S x) :
    ∃ P, presRoots S u P = l := by
  induction l generalizing u with
  | nil => exact ⟨[], rfl⟩
  | cons x l ih =>
    obtain ⟨v, j, rfl⟩ := exists_word_of_isRealRoot (hl x (by simp))
    obtain ⟨P, hP⟩ := ih (u ++ (u.reverse ++ v) ++ [j]) fun y hy => hl y (by simp [hy])
    refine ⟨(u.reverse ++ v, j) :: P, ?_⟩
    rw [presRoots_cons, hP, ← List.append_assoc, Kac.prod_append, Kac.prod_append,
      prod_mul_prod_reverse hS, Matrix.one_mul]

end Pres

end QuiverMutation.ST
