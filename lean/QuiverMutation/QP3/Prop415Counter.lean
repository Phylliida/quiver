import QuiverMutation.QP3.Reduced

/-!
# DWZ I, Proposition 4.15: the "if" direction fails as literally stated

DWZ Prop. 4.15: "The reduced part `(A_red, S_red)` of a QP `(A, S)` is 2-acyclic if and only if
`D^{b_1 … b_N}_{a_1 … a_N}(S) ≠ 0` for some collection of arrows as above", where `{a_1, b_1, …, a_N, b_N}` is a
maximal collection of distinct arrows such that each `b_k a_k` is a cyclic 2-path, and
`D(S) = det (x_{b_q a_p})_{p,q}`, `x_{b a}` = the sum of the coefficients of `b a` and `a b` in `S` (`0` unless `b a`
is a cyclic 2-path).

Counterexample (`dwz_prop_4_15_if_false`): vertices `0, 1`, arrows `a₁, a₂ : 0 → 1` (`0, 1 : Fin 4`) and
`b₁, b₂ : 1 → 0` (`2, 3`), `S = (a₁ + a₂)(b₁ + b₂)` (satisfies DWZ (4.1), (4.2)). The maximal collection
`(a'_1, b'_1) = (a₁, b₁)`, `(a'_2, b'_2) = (b₂, a₂)` has `D = x_{b₁a₁} x_{a₂b₂} - x_{a₂a₁} x_{b₁b₂} = 1·1 - 0·0 = 1`,
but `A_triv = ∂S = span{a₁ + a₂, b₁ + b₂}`, so every reduced part has one arrow `0 → 1` and one arrow `1 → 0`.
(The statement becomes correct if, for each pair of vertices, all `a_k` between them point the same way; the rank
form is `reduced_twoAcyclic_iff`.)
-/

namespace QuiverMutation.QP

open Finset Quiv CPA

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k]

/-! ### DWZ's determinant `D` and maximal collections -/

/-- `x_{u v}`: the sum of the coefficients of the 2-paths `u v` and `v u` in `S` (DWZ, before Prop. 4.15);
`0` unless `u v` is a cyclic 2-path. -/
noncomputable def xcoef {Q : Quiv V} (S : CPA Q k) (u v : Q.Arr) : k :=
  if h : Q.tl u = Q.hd v ∧ Q.tl v = Q.hd u then
    S.coeff ((Path.ofArr u).comp (Path.ofArr v) h.1) + S.coeff ((Path.ofArr v).comp (Path.ofArr u) h.2)
  else 0

/-- DWZ (4.17): `D^{b_1 … b_N}_{a_1 … a_N}(S) = det (x_{b_q a_p})_{p,q}`. -/
noncomputable def Ddet {Q : Quiv V} (S : CPA Q k) {N : ℕ} (a b : Fin N → Q.Arr) : k :=
  Matrix.det (Matrix.of fun p q => xcoef S (b q) (a p))

/-- `{a_1, b_1, …, a_N, b_N}` is a maximal collection of distinct arrows such that each `b_k a_k` is a cyclic
2-path (DWZ, before Prop. 4.15). -/
def IsMaxCollection (Q : Quiv V) {N : ℕ} (a b : Fin N → Q.Arr) : Prop :=
  Function.Injective (Sum.elim a b) ∧ (∀ p, Q.tl (b p) = Q.hd (a p) ∧ Q.tl (a p) = Q.hd (b p)) ∧
    ∀ u v : Q.Arr, (∀ p, a p ≠ u ∧ b p ≠ u) → (∀ p, a p ≠ v ∧ b p ≠ v) → u ≠ v →
      ¬ (Q.tl v = Q.hd u ∧ Q.tl u = Q.hd v)

/-! ### The example -/

/-- Vertices `0, 1`; arrows `0 = a₁, 1 = a₂ : 0 → 1` and `2 = b₁, 3 = b₂ : 1 → 0`. -/
abbrev q22 : Quiv (Fin 2) where
  Arr := Fin 4
  hd := ![1, 1, 0, 0]
  tl := ![0, 0, 1, 1]

lemma q22_noLoops : q22.NoLoops := by unfold Quiv.NoLoops; decide

/-- `S = (a₁ + a₂)(b₁ + b₂)`. -/
noncomputable def s22 : CPA q22 k := (arr 0 + arr 1) * (arr 2 + arr 3)

lemma s22_eq : (s22 : CPA q22 k) = arr 0 * arr 2 + arr 0 * arr 3 + arr 1 * arr 2 + arr 1 * arr 3 := by
  simp only [s22, add_mul, mul_add]; abel

/-- The 2-path `x y`. -/
def p22 (x y : Fin 4) (h : q22.tl x = q22.hd y) : Path q22 :=
  (Path.ofArr (Q := q22) x).comp (Path.ofArr (Q := q22) y) h

lemma arr_mul_arr22 (x y : Fin 4) (h : q22.tl x = q22.hd y) :
    (arr x * arr y : CPA q22 k) = single (p22 x y h) := by
  rw [arr, arr, single_mul_single, dif_pos (show (Path.ofArr (Q := q22) x).tl = (Path.ofArr (Q := q22) y).hd from h)]; rfl

lemma coeff_s22 (q : Path q22) : (s22 : CPA q22 k).coeff q =
    (if q = p22 0 2 rfl then 1 else 0) + (if q = p22 0 3 rfl then 1 else 0) +
      (if q = p22 1 2 rfl then 1 else 0) + (if q = p22 1 3 rfl then 1 else 0) := by
  rw [s22_eq, arr_mul_arr22 0 2 rfl, arr_mul_arr22 0 3 rfl, arr_mul_arr22 1 2 rfl, arr_mul_arr22 1 3 rfl]
  simp only [coeff_add, coeff_single]

lemma s22_isPot : (s22 : CPA q22 k).IsPot := by
  rw [s22_eq]
  exact (((isPot_arr_mul_arr _ _ rfl rfl).add (isPot_arr_mul_arr _ _ rfl rfl)).add
    (isPot_arr_mul_arr _ _ rfl rfl)).add (isPot_arr_mul_arr _ _ rfl rfl)

lemma lenComp_s22 : lenComp 2 (s22 : CPA q22 k) = s22 := by
  rw [s22_eq]
  simp only [lenComp_add, lenComp_arr_mul_arr (Q := q22) (k := k) 0 2 rfl,
    lenComp_arr_mul_arr (Q := q22) (k := k) 0 3 rfl, lenComp_arr_mul_arr (Q := q22) (k := k) 1 2 rfl,
    lenComp_arr_mul_arr (Q := q22) (k := k) 1 3 rfl]

/-- The example as an (ungraded) QP. -/
noncomputable abbrev P22 : GQP (Fin 2) k Unit 0 where
  Q := q22
  d := fun _ => 0
  S := s22
  noLoops := q22_noLoops
  isPot := s22_isPot
  homog := fun _ _ => Subsingleton.elim _ _

/-- Paths with the same word of length 2 are equal. -/
lemma path22_eq {p q : Path q22} {x y : Fin 4} (hp : p.w = [x, y]) (hq : q.w = [x, y]) : p = q := by
  refine Path.eq_of_w_tl (hp.trans hq.symm) ?_
  have h1 := p.valid
  have h2 := q.valid
  rw [hp] at h1
  rw [hq] at h2
  simp only [Quiv.IsPath] at h1 h2
  rw [← h1.2.2, ← h2.2.2]

lemma w_of_coeff_s22 {q : Path q22} (h : (s22 : CPA q22 k).coeff q ≠ 0) :
    ∃ x y : Fin 4, q.w = [x, y] ∧ x.val < 2 ∧ 2 ≤ y.val := by
  rw [coeff_s22] at h
  by_cases h02 : q = p22 0 2 rfl
  · exact ⟨0, 2, by rw [h02]; rfl, by decide, by decide⟩
  by_cases h03 : q = p22 0 3 rfl
  · exact ⟨0, 3, by rw [h03]; rfl, by decide, by decide⟩
  by_cases h12 : q = p22 1 2 rfl
  · exact ⟨1, 2, by rw [h12]; rfl, by decide, by decide⟩
  by_cases h13 : q = p22 1 3 rfl
  · exact ⟨1, 3, by rw [h13]; rfl, by decide, by decide⟩
  simp [h02, h03, h12, h13] at h

/-- `S` satisfies DWZ (4.2): no two cyclically equivalent paths occur in `S`. -/
lemma s22_noCycRepeats : NoCycRepeats (s22 : CPA q22 k) := by
  intro p q hp hq hpq
  obtain ⟨x, y, hpw, hx, hy⟩ := w_of_coeff_s22 hp
  obtain ⟨x', y', hqw, hx', hy'⟩ := w_of_coeff_s22 hq
  obtain ⟨n, rfl⟩ := Path.mem_orbit.1 hpq
  have hc : p.IsCyc := s22_isPot p hp
  rw [Path.iterate_w hc, hpw] at hqw
  have hrot : [x, y].rotate n = [x, y] ∨ [x, y].rotate n = [y, x] := by
    rw [← List.rotate_mod]
    have : n % [x, y].length < 2 := Nat.mod_lt _ (by simp)
    interval_cases h : n % [x, y].length <;> simp
  rcases hrot with h | h
  · rw [h] at hqw
    exact path22_eq hpw (by rw [Path.iterate_w hc, hpw, h])
  · rw [h] at hqw
    simp only [List.cons.injEq, and_true] at hqw
    omega

/-! ### The trivial arrow span -/

lemma cder_s22 (c : Fin 4) : cder c (s22 : CPA q22 k) =
    if c.val < 2 then arr 2 + arr 3 else arr 0 + arr 1 := by
  rw [s22_eq]
  simp only [cder_add]
  rw [cder_arr_mul_arr _ _ (by decide) rfl rfl, cder_arr_mul_arr _ _ (by decide) rfl rfl,
    cder_arr_mul_arr _ _ (by decide) rfl rfl, cder_arr_mul_arr _ _ (by decide) rfl rfl]
  fin_cases c <;> simp

lemma arr01_ne_zero : (arr 0 + arr 1 : CPA q22 k) ≠ 0 := by
  intro h
  have := congrArg (fun f : CPA q22 k => f.coeff (Path.ofArr 0)) h
  simp only [coeff_add, coeff_arr_ofArr, coeff_zero] at this
  simp at this

/-- The block `0 → 1` of `A_triv = ∂S⁽²⁾` is `span{a₁ + a₂}`, of dimension `1`. -/
lemma finrank_triv01 :
    Module.finrank k ((trivSpan (P22 (k := k)).S).map (blkLin (P22 (k := k)).d 0 1 0)) = 1 := by
  have hblk : ∀ c : Fin 4, blkLin (P22 (k := k)).d 0 1 0 (cder c (lenComp 2 (s22 : CPA q22 k))) =
      if c.val < 2 then 0 else arr 0 + arr 1 := by
    intro c
    rw [lenComp_s22, cder_s22]
    split_ifs
    · rw [map_add, blkLin_arr, blkLin_arr]; simp
    · rw [map_add, blkLin_arr, blkLin_arr]; simp
  have hspan : (trivSpan (P22 (k := k)).S).map (blkLin (P22 (k := k)).d 0 1 0) =
      Submodule.span k {arr 0 + arr 1} := by
    show (Submodule.span k (Set.range fun c => cder c (lenComp 2 (s22 : CPA q22 k)))).map _ = _
    rw [Submodule.map_span, ← Set.range_comp]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      simp only [Function.comp_apply, hblk]
      split_ifs
      · exact Submodule.zero_mem _
      · exact Submodule.subset_span rfl
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨2, by simp only [Function.comp_apply, hblk]; rfl⟩
  rw [hspan, finrank_span_singleton arr01_ne_zero]

/-- **DWZ Prop. 4.15, "if" direction, is false as stated.** The QP `(A, S)` above satisfies DWZ (4.1), (4.2); it
has a maximal collection with `D(S) = 1 ≠ 0`; it has a splitting into a trivial and a reduced part (DWZ Thm 4.6);
and no reduced part of it is 2-acyclic. -/
theorem dwz_prop_4_15_if_false :
    q22.NoLoops ∧ NoCycRepeats (s22 : CPA q22 k) ∧
    IsMaxCollection q22 (N := 2) ![0, 3] ![2, 1] ∧
    Ddet (s22 : CPA q22 k) (N := 2) ![0, 3] ![2, 1] = 1 ∧
    (∃ Pt Pr : GQP (Fin 2) k Unit 0, Pt.IsTrivial ∧ Pr.IsReduced ∧ GRightEquiv P22 (Pt.sum Pr)) ∧
    ∀ Pt Pr : GQP (Fin 2) k Unit 0, Pt.IsTrivial → Pr.IsReduced → GRightEquiv P22 (Pt.sum Pr) →
      ¬ Pr.Q.TwoAcyclic := by
  refine ⟨q22_noLoops, s22_noCycRepeats, ⟨by decide, by decide, by decide⟩, ?_, GQP.exists_split _, ?_⟩
  · rw [Ddet, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    show xcoef s22 2 0 * xcoef s22 1 3 - xcoef s22 1 0 * xcoef s22 2 3 = (1 : k)
    simp only [xcoef]
    rw [dif_pos (by decide), dif_pos (by decide), dif_neg (by decide), dif_neg (by decide)]
    simp only [coeff_s22]
    simp [p22, Path.ext_iff, Path.comp, Path.ofArr]
  · intro Pt Pr hPt hPr e h
    have := (reduced_twoAcyclic_iff P22 hPt hPr e).1 h 0 1 (by decide)
    rw [finrank_triv01] at this
    have h1 : narr q22 0 1 = 2 := by decide
    have h2 : narr q22 1 0 = 2 := by decide
    change (1 : ℕ) = min (narr q22 0 1) (narr q22 1 0) at this
    rw [h1, h2] at this
    norm_num at this

end QuiverMutation.QP
