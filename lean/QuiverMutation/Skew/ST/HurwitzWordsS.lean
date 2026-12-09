import QuiverMutation.Skew.ST.HurwitzBasicS
import QuiverMutation.ST.HurwitzWords

/-!
# Words in the simple reflections, symmetrizable case (species port of `ST/HurwitzWords`)

The word-level facts of `ST/HurwitzWords.lean` that use the symmetric form, re-proved for `cartan B` with
`IsSymz d B` and the coroot reflections `reflMatS d B` (the purely combinatorial ones — `presRoots`,
`fullWord`, `gaps`, … — are reused from the library):
`prod_mul_prod_reverseS`, `reflMatS_prod_mul` (`s_{u v} u = u s_v` for a real root `v`),
`prod_ne_one_of_nodupS`, `exists_signChangeS`, **`lprod_presRootsS`** (Lemma A) and `exists_presRootsS`.
-/

namespace QuiverMutation.Skew

open Matrix QuiverMutation.SignCohSym
open QuiverMutation.ST (presRoots fullWord gaps presRoots_cons gaps_cons isRealRoot_prod_mulVec
  exists_word_of_isRealRoot prod_mulVec_apply_of_not_mem)

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

lemma prod_mul_prod_reverseS (u : List (Fin n)) :
    Kac.prod (cartan B) u * Kac.prod (cartan B) u.reverse = 1 := by
  induction u with
  | nil => simp [Kac.prod_nil]
  | cons a u ih =>
    rw [List.reverse_cons, Kac.prod_concat, Kac.prod_cons, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Kac.prod (cartan B) u), ih, Matrix.one_mul]
    exact r_mul_r_S B a

lemma prod_reverse_mul_prodS (u : List (Fin n)) :
    Kac.prod (cartan B) u.reverse * Kac.prod (cartan B) u = 1 := by
  simpa using prod_mul_prod_reverseS (B := B) u.reverse

lemma prod_cancel_rightS (u : List (Fin n)) {M N : Mat n}
    (h : M * Kac.prod (cartan B) u = N * Kac.prod (cartan B) u) : M = N := by
  have := congrArg (· * Kac.prod (cartan B) u.reverse) h
  simpa only [Matrix.mul_assoc, prod_mul_prod_reverseS, Matrix.mul_one] using this

lemma prod_cancel_leftS (u : List (Fin n)) {M N : Mat n}
    (h : Kac.prod (cartan B) u * M = Kac.prod (cartan B) u * N) : M = N := by
  have := congrArg (Kac.prod (cartan B) u.reverse * ·) h
  simpa only [← Matrix.mul_assoc, prod_reverse_mul_prodS, Matrix.one_mul] using this

lemma prod_reverse_mulVecS {u : List (Fin n)} {v w : Vec n} (h : Kac.prod (cartan B) u *ᵥ v = w) :
    v = Kac.prod (cartan B) u.reverse *ᵥ w := by
  rw [← h, mulVec_mulVec, prod_reverse_mul_prodS, one_mulVec]

/-- Conjugation by a word: `s_{u v} u = u s_v` for a real root `v`. -/
lemma reflMatS_prod_mul (h : IsSymz d B) (u : List (Fin n)) {v : Vec n} (hv : IsRealRoot (cartan B) v) :
    reflMatS d B (Kac.prod (cartan B) u *ᵥ v) * Kac.prod (cartan B) u =
      Kac.prod (cartan B) u * reflMatS d B v := by
  induction u with
  | nil => simp [Kac.prod_nil]
  | cons a u ih =>
    have hw := isRealRoot_prod_mulVec u hv
    rw [Kac.prod_cons, ← mulVec_mulVec]
    change reflMatS d B (rS B a *ᵥ _) * (rS B a * _) = rS B a * _ * _
    rw [← rS_mul_reflMatS_mul_rS h hw a, Matrix.mul_assoc _ (rS B a), ← Matrix.mul_assoc (rS B a) (rS B a),
      r_mul_r_S, Matrix.one_mul, Matrix.mul_assoc, ih, ← Matrix.mul_assoc]

/-- A product of distinct simple reflections is not the identity. -/
lemma prod_ne_one_of_nodupS {u : List (Fin n)} (hu : u.Nodup) (hne : u ≠ []) :
    Kac.prod (cartan B) u ≠ 1 := by
  intro h1
  obtain ⟨u0, a, rfl⟩ : ∃ u0 a, u = u0 ++ [a] := ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
  have ha : a ∉ u0 := by
    rw [List.nodup_append] at hu
    intro h; exact hu.2.2 a h a (by simp) rfl
  have key := congrFun (congrArg (· *ᵥ simple a) h1) a
  simp only [Kac.prod_concat, ← mulVec_mulVec, one_mulVec] at key
  rw [prod_mulVec_apply_of_not_mem a u0 ha, Kac.r_mulVec] at key
  have h2 := cartan_mulVec_simple_self B a
  simp [simple] at key h2
  linarith

/-- If the word `x` sends the positive real root `v` to a vector that is not `≥ 0`, then
`x = A ++ s :: C` with `C v = e_s`. -/
theorem exists_signChangeS (h : IsSymz d B) :
    ∀ (x : List (Fin n)) {v : Vec n}, IsRealRoot (cartan B) v → Nonneg v →
      ¬ Nonneg (Kac.prod (cartan B) x *ᵥ v) →
      ∃ (A : List (Fin n)) (s : Fin n) (C : List (Fin n)),
        x = A ++ s :: C ∧ Kac.prod (cartan B) C *ᵥ v = simple s
  | [], v, _, hv, hneg => absurd (by simpa [Kac.prod_nil] using hv) hneg
  | y :: x, v, hr, hv, hneg => by
    by_cases h' : Nonneg (Kac.prod (cartan B) x *ᵥ v)
    · refine ⟨[], y, x, rfl, ?_⟩
      by_contra hne
      apply hneg
      rw [Kac.prod_cons, ← mulVec_mulVec]
      exact reflSimple_nonneg_of_neS h (isRealRoot_prod_mulVec x hr) h' hne
    · obtain ⟨A, s, C, rfl, hC⟩ := exists_signChangeS h x hr hv h'
      exact ⟨y :: A, s, C, rfl, hC⟩

/-- **Lemma A.** `s_{β_0} ⋯ s_{β_{m-1}} · (u w_0 j_0 ⋯ w_{m-1} j_{m-1}) = u w_0 ⋯ w_{m-1}`. -/
theorem lprod_presRootsS (h : IsSymz d B) (u : List (Fin n)) (P : List (List (Fin n) × Fin n)) :
    lprod d B (presRoots (cartan B) u P) * Kac.prod (cartan B) (u ++ fullWord P) =
      Kac.prod (cartan B) (u ++ gaps P) := by
  induction P generalizing u with
  | nil => simp [presRoots, fullWord, gaps]
  | cons e P ih =>
    obtain ⟨w, j⟩ := e
    have e1 : u ++ fullWord ((w, j) :: P) = (u ++ w ++ [j]) ++ fullWord P := by simp [fullWord]
    have e3 : Kac.prod (cartan B) (u ++ w ++ [j] ++ gaps P) =
        Kac.prod (cartan B) (u ++ w) * (Kac.r (cartan B) j * Kac.prod (cartan B) (gaps P)) := by
      rw [Kac.prod_append, Kac.prod_concat, Matrix.mul_assoc]
    rw [presRoots_cons, lprod_cons, e1, Matrix.mul_assoc, ih, e3, ← Matrix.mul_assoc,
      reflMatS_prod_mul h _ (IsRealRoot.simple j), Matrix.mul_assoc,
      ← Matrix.mul_assoc (reflMatS d B (simple j)), reflMatS_simple h j,
      show rS B j * Kac.r (cartan B) j = 1 from r_mul_r_S B j, Matrix.one_mul, gaps_cons,
      ← List.append_assoc, Kac.prod_append, Kac.prod_append, Kac.prod_append]

/-- Every list of real roots is presented by some `P`, after any prefix word `u`. -/
lemma exists_presRootsS (u : List (Fin n)) {l : List (Vec n)} (hl : ∀ x ∈ l, IsRealRoot (cartan B) x) :
    ∃ P, presRoots (cartan B) u P = l := by
  induction l generalizing u with
  | nil => exact ⟨[], rfl⟩
  | cons x l ih =>
    obtain ⟨v, j, rfl⟩ := exists_word_of_isRealRoot (hl x (by simp))
    obtain ⟨P, hP⟩ := ih (u ++ (u.reverse ++ v) ++ [j]) fun y hy => hl y (by simp [hy])
    refine ⟨(u.reverse ++ v, j) :: P, ?_⟩
    rw [presRoots_cons, hP, ← List.append_assoc, Kac.prod_append, Kac.prod_append,
      prod_mul_prod_reverseS, Matrix.one_mul]

end QuiverMutation.Skew
