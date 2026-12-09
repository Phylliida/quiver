import QuiverMutation.COQ4.LeafRec

/-!
# Computable Alexander polynomials of parent-ordered forests

A quiver on vertices `0, 1, …` (given by `b : ℕ → ℕ → ℤ`) is *parent ordered* by `pa : ℕ → ℕ` if
every vertex `v > 0` is joined to exactly one smaller vertex, namely `pa v < v`, by a single arrow,
and `0` is joined to no smaller vertex. For every increasing list `T` of vertices, the largest vertex
of `T` is then a leaf (or isolated) in the subquiver induced on `T`, so `alexPoly_leaf_gen` gives a
recursion that stays among induced subquivers (with the induced linear order). `apoly` evaluates it
on coefficient lists; `apoly_spec` proves it correct.
-/

namespace QuiverMutation.COQ4

open Matrix QuiverMutation QuiverMutation.COQ Polynomial

/-! ### Polynomials as coefficient lists (constant term first) -/

/-- Sum of coefficient lists. -/
def padd : List ℤ → List ℤ → List ℤ
  | [], l => l
  | a :: l, [] => a :: l
  | a :: l, b :: r => (a + b) :: padd l r

/-- Multiplication by `t - 1`. -/
def pXm1 (l : List ℤ) : List ℤ := padd (0 :: l) (l.map (fun a => -a))

/-- The polynomial with coefficient list `l`. -/
noncomputable def toPoly : List ℤ → ℤ[X]
  | [] => 0
  | a :: l => C a + X * toPoly l

@[simp] lemma toPoly_nil : toPoly [] = 0 := rfl
@[simp] lemma toPoly_cons (a : ℤ) (l : List ℤ) : toPoly (a :: l) = C a + X * toPoly l := rfl

lemma toPoly_padd : ∀ l r : List ℤ, toPoly (padd l r) = toPoly l + toPoly r
  | [], l => by simp [padd]
  | a :: l, [] => by simp [padd]
  | a :: l, b :: r => by simp only [padd, toPoly_cons, toPoly_padd l r, C_add]; ring

lemma toPoly_neg : ∀ l : List ℤ, toPoly (l.map (fun a => -a)) = - toPoly l
  | [] => by simp
  | a :: l => by simp only [List.map_cons, toPoly_cons, toPoly_neg l, C_neg]; ring

lemma toPoly_pXm1 (l : List ℤ) : toPoly (pXm1 l) = (X - 1) * toPoly l := by
  simp only [pXm1, toPoly_padd, toPoly_cons, toPoly_neg, C_0]; ring

lemma coeff_toPoly : ∀ (l : List ℤ) (i : ℕ), (toPoly l).coeff i = l.getD i 0
  | [], i => by simp
  | a :: l, 0 => by simp
  | a :: l, i + 1 => by
    rw [toPoly_cons, coeff_add, coeff_C, coeff_X_mul, coeff_toPoly l i, if_neg (Nat.succ_ne_zero i)]
    simp

/-- Coefficient lists of equal length with equal polynomials are equal. -/
lemma eq_of_toPoly_eq {l r : List ℤ} (hlen : l.length = r.length) (h : toPoly l = toPoly r) :
    l = r := by
  apply List.ext_getElem hlen
  intro i h1 h2
  have := congrArg (fun p => p.coeff i) h
  simp only [coeff_toPoly] at this
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

/-! ### The recursion -/

/-- `Δ` of the subquiver induced on the increasing list `T` of vertices of a parent-ordered forest
(with fuel `f ≥ T.length`). -/
def apoly (pa : ℕ → ℕ) : ℕ → List ℕ → List ℤ
  | 0, _ => [1]
  | f + 1, T =>
    match T.reverse with
    | [] => [1]
    | v :: R =>
      if 0 < v ∧ pa v ∈ R.reverse then
        padd (pXm1 (apoly pa f R.reverse))
          (0 :: apoly pa f (R.reverse.eraseIdx (R.reverse.idxOf (pa v))))
      else pXm1 (apoly pa f R.reverse)

lemma apoly_nil (pa : ℕ → ℕ) : ∀ f, apoly pa f [] = [1]
  | 0 => rfl
  | _ + 1 => rfl

lemma apoly_snoc (pa : ℕ → ℕ) (f : ℕ) (T : List ℕ) (v : ℕ) :
    apoly pa (f + 1) (T ++ [v]) =
      if 0 < v ∧ pa v ∈ T then
        padd (pXm1 (apoly pa f T)) (0 :: apoly pa f (T.eraseIdx (T.idxOf (pa v))))
      else pXm1 (apoly pa f T) := by
  simp only [apoly, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.reverse_reverse]

/-- The matrix of the subquiver on the vertices `g 0, …, g (k-1)`. -/
def subMat (b : ℕ → ℕ → ℤ) (k : ℕ) (g : ℕ → ℕ) : Mat k := fun i j => b (g i) (g j)

lemma alexPoly_zero_size (B : Mat 0) : alexPoly (companion B) = 1 := by
  simp [alexPoly]

/-- Hypotheses: `b` is skew-symmetric, entries have square `≤ 1`, and below `N` the quiver is
parent ordered by `pa`. -/
structure ParentOrdered (b : ℕ → ℕ → ℤ) (pa : ℕ → ℕ) (N : ℕ) : Prop where
  skew : ∀ i j, b i j = - b j i
  sq_le : ∀ i j, b i j ^ 2 ≤ 1
  supp : ∀ i v, i < v → v < N → (b i v ≠ 0 ↔ (0 < v ∧ pa v = i))

lemma ParentOrdered.diag {b : ℕ → ℕ → ℤ} {pa : ℕ → ℕ} {N : ℕ} (h : ParentOrdered b pa N) (i : ℕ) :
    b i i = 0 := by
  have := h.skew i i; omega

lemma subMat_skew {b : ℕ → ℕ → ℤ} (hb : ∀ i j, b i j = - b j i) (k : ℕ) (g : ℕ → ℕ) :
    IsSkew (subMat b k g) := fun i j => by simp only [subMat]; rw [hb]

/-- **Correctness of `apoly`.** -/
theorem apoly_spec {b : ℕ → ℕ → ℤ} {pa : ℕ → ℕ} {N : ℕ} (h : ParentOrdered b pa N) :
    ∀ (f : ℕ) (T : List ℕ) (k : ℕ), T.length = k → k ≤ f → T.Pairwise (· < ·) → (∀ x ∈ T, x < N) →
      toPoly (apoly pa f T) = alexPoly (companion (subMat b k (fun i => T.getD i 0))) := by
  intro f
  induction f with
  | zero =>
    intro T k hk hf _ _
    obtain rfl : k = 0 := by omega
    rw [apoly, alexPoly_zero_size]; simp
  | succ f ih =>
    intro T k hk hf hsort hlt
    rcases hT : T.reverse with _ | ⟨v, R⟩
    · have : T = [] := List.reverse_eq_nil_iff.1 hT
      subst this
      obtain rfl : k = 0 := by simpa using hk.symm
      rw [apoly_nil, alexPoly_zero_size]; simp
    have hTe : T = R.reverse ++ [v] := by
      rw [← List.reverse_reverse T, hT]; simp
    set T' := R.reverse with hT'
    subst hTe
    have hlenT : (T' ++ [v]).length = T'.length + 1 := by simp
    rw [List.pairwise_append] at hsort
    obtain ⟨hs1, -, hs3⟩ := hsort
    have hvlt : ∀ x ∈ T', x < v := fun x hx => hs3 x hx v (by simp)
    have hlt' : ∀ x ∈ T', x < N := fun x hx => hlt x (by simp [hx])
    have hvN : v < N := hlt v (by simp)
    rw [apoly_snoc]
    by_cases hnil : T' = []
    · -- a single vertex
      rw [hnil] at hlenT hk ⊢
      obtain rfl : k = 1 := by simpa using hk.symm
      simp only [List.not_mem_nil, and_false, if_false, toPoly_pXm1, apoly_nil, toPoly_cons,
        toPoly_nil]
      simp [alexPoly, det_unique, companion, subMat]
    obtain ⟨m, hm⟩ : ∃ m, T'.length = m + 1 := ⟨T'.length - 1, by
      have := List.length_pos_iff.2 hnil; omega⟩
    obtain rfl : k = m + 2 := by omega
    have hskew := subMat_skew h.skew (m + 2) (fun i => (T' ++ [v]).getD i 0)
    set g : ℕ → ℕ := fun i => (T' ++ [v]).getD i 0 with hg
    have hgT' : ∀ i, i < T'.length → g i = T'.getD i 0 := fun i hi => by
      simp only [hg]; exact List.getD_append _ _ _ _ hi
    have hglast : g (m + 1) = v := by
      simp only [hg]; rw [List.getD_append_right _ _ _ _ (by omega)]; simp [hm]
    -- the restriction to `T'`
    have hsub1 : (subMat b (m + 2) g).submatrix Fin.castSucc Fin.castSucc =
        subMat b (m + 1) (fun i => T'.getD i 0) := by
      ext i j
      simp only [submatrix_apply, subMat, Fin.coe_castSucc]
      rw [hgT' i (by omega), hgT' j (by omega)]
    have ih1 := ih T' (m + 1) hm (by omega) hs1 hlt'
    have hnd : T'.Nodup := hs1.nodup
    by_cases hp : 0 < v ∧ pa v ∈ T'
    · rw [if_pos hp, toPoly_padd, toPoly_pXm1, toPoly_cons, C_0, zero_add]
      set q := T'.idxOf (pa v) with hq
      have hqlt : q < T'.length := List.idxOf_lt_length_of_mem hp.2
      have hTq : T'[q] = pa v := List.getElem_idxOf hqlt
      set p : Fin (m + 1) := ⟨q, by omega⟩ with hpdef
      have hleaf : ∀ j : Fin (m + 2), j ≠ p.castSucc → subMat b (m + 2) g j (Fin.last (m + 1)) = 0 := by
        intro j hj
        simp only [subMat, Fin.val_last, hglast]
        by_cases hjl : (j : ℕ) = m + 1
        · rw [hjl, hglast, h.diag]
        have hj' : (j : ℕ) < T'.length := by omega
        rw [hgT' _ hj', List.getD_eq_getElem _ _ hj']
        have hmem : T'[(j : ℕ)] ∈ T' := List.getElem_mem hj'
        by_contra hne0
        have := (h.supp _ _ (hvlt _ hmem) hvN).1 hne0
        have hjq : T'[(j : ℕ)] = T'[q] := by rw [hTq, this.2]
        rw [hnd.getElem_inj_iff] at hjq
        exact hj (Fin.ext (by simp [p, hjq]))
      rw [alexPoly_leaf_gen _ hskew p hleaf, hsub1, ← ih1]
      -- the entry `b_{p,last}`
      have hbent : subMat b (m + 2) g p.castSucc (Fin.last (m + 1)) = b (pa v) v := by
        simp only [subMat, Fin.coe_castSucc, Fin.val_last, hglast]
        rw [hgT' q hqlt, List.getD_eq_getElem _ _ hqlt, hTq]
      have hb1 : (C (b (pa v) v) : ℤ[X]) ^ 2 = 1 := by
        have hne0 : b (pa v) v ≠ 0 := (h.supp _ _ (hvlt _ hp.2) hvN).2 ⟨hp.1, rfl⟩
        have h1 := h.sq_le (pa v) v
        have h2 : b (pa v) v ^ 2 = 1 := by
          have : 0 < b (pa v) v ^ 2 := by positivity
          omega
        rw [← C_pow, h2, C_1]
      rw [hbent, hb1]
      -- the restriction to `T' ∖ {pa v}`
      have hlenE : (T'.eraseIdx q).length = m := by
        rw [List.length_eraseIdx, if_pos hqlt]; omega
      have hsub2 : (subMat b (m + 2) g).submatrix (Fin.castSucc ∘ p.succAbove)
          (Fin.castSucc ∘ p.succAbove) = subMat b m (fun i => (T'.eraseIdx q).getD i 0) := by
        have key : ∀ i : Fin m, g ((p.succAbove i : Fin (m + 1)) : ℕ) = (T'.eraseIdx q).getD i 0 := by
          intro i
          have hi : (i : ℕ) < (T'.eraseIdx q).length := by omega
          rw [List.getD_eq_getElem _ _ hi, List.getElem_eraseIdx]
          by_cases hiq : (i : ℕ) < q
          · have : p.succAbove i = i.castSucc :=
              Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simpa [p] using hiq)
            rw [this, dif_pos hiq, Fin.coe_castSucc, hgT' _ (by omega), List.getD_eq_getElem]
          · have : p.succAbove i = i.succ :=
              Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp [p]; omega)
            rw [this, dif_neg hiq, Fin.val_succ, hgT' _ (by omega), List.getD_eq_getElem]
        ext i j
        simp only [submatrix_apply, subMat, Function.comp_apply, Fin.coe_castSucc]
        rw [key i, key j]
      have hsortE : (T'.eraseIdx q).Pairwise (· < ·) := hs1.sublist (List.eraseIdx_sublist _ _)
      have hltE : ∀ x ∈ T'.eraseIdx q, x < N :=
        fun x hx => hlt' x ((List.eraseIdx_sublist _ _).subset hx)
      rw [hsub2, ← ih _ m hlenE (by omega) hsortE hltE]
      ring
    · rw [if_neg hp, toPoly_pXm1]
      have hall : ∀ j : Fin (m + 2), subMat b (m + 2) g j (Fin.last (m + 1)) = 0 := by
        intro j
        simp only [subMat, Fin.val_last, hglast]
        by_cases hjl : (j : ℕ) = m + 1
        · rw [hjl, hglast, h.diag]
        have hj' : (j : ℕ) < T'.length := by omega
        rw [hgT' _ hj', List.getD_eq_getElem _ _ hj']
        have hmem : T'[(j : ℕ)] ∈ T' := List.getElem_mem hj'
        by_contra hne0
        have := (h.supp _ _ (hvlt _ hmem) hvN).1 hne0
        exact hp ⟨this.1, this.2 ▸ hmem⟩
      have hleaf : ∀ j : Fin (m + 2), j ≠ (0 : Fin (m + 1)).castSucc →
          subMat b (m + 2) g j (Fin.last (m + 1)) = 0 := fun j _ => hall j
      have hz := hall (0 : Fin (m + 1)).castSucc
      rw [alexPoly_leaf_gen _ hskew 0 hleaf, hz, hsub1, ← ih1]
      simp

end QuiverMutation.COQ4
