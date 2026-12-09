import QuiverMutation.COQ2.FiniteTypeTP

/-!
# Exceptional quivers of finite mutation type ([FN, Prop 16.12], partial)

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604 (version of May 15, 2026).
[DO] H. Derksen, T. Owen, *New graphs of finite mutation type*, arXiv:0804.0787 (quivers `X_6`, `X_7`,
`Ê_6`, `Ê_7`, `Ê_8` transcribed from the source `mutationfinite.tex`, §1.3, §3).

* `fn_prop_16_12_E`, `fn_prop_16_12_affineE`: quivers of finite mutation type `E_k`, `E_k^{(1)}`
  (`k = 6, 7, 8`) are totally proper (they are mutation-acyclic; [Ne, Thm 1.1]).
* `fn_prop_16_12_X6`, `fn_prop_16_12_X7`: quivers of type `X_6` or `X_7` are not totally proper.
  Following [FN]: `μ_a μ_c` of the `X_6` (resp. `X_7`) quiver contains, as a full subquiver, the quiver of
  a triangulation of a once-punctured annulus, which has five chordless cycles covering every arrow
  twice, three of them oriented; winding numbers of a totally proper ordering ([FN, Cor 14.10]) would
  have odd sum, but such a sum is always even ([FN, Cor 16.9]).
* The elliptic types `E_k^{(1,1)}` are proved in `QuiverMutationHeavy/Elliptic.lean` (kernel-checked certificates; opt-in library `QuiverMutationHeavy`).
-/

namespace QuiverMutation.COQ2

open Matrix QuiverMutation QuiverMutation.COQ QuiverMutation.FiniteType

variable {n : ℕ}

/-- The quiver with the listed arrows `i → j` (single arrows). -/
def arrowsMat (n : ℕ) (L : List (Fin n × Fin n)) : Mat n :=
  fun i j => if (i, j) ∈ L then 1 else if (j, i) ∈ L then -1 else 0

/-! ### `E_k` and `E_k^{(1)}` -/

/-- **[FN, Prop 16.12]**, type `E_k`: every quiver of finite mutation type `E_6`, `E_7`, `E_8` (mutation
equivalent to an orientation of the Dynkin diagram `E_k`) is totally proper. -/
theorem fn_prop_16_12_E {B : Mat n} (hB : IsSkew B) (hk : n = 6 ∨ n = 7 ∨ n = 8) {Q : Mat n}
    (hQ : IsOrientationOf DynkinFamily.E Q) (hm : MutEquiv B Q) : IsTotallyProperQuiver B :=
  fn_thm_15_3_dynkin hB (X := DynkinFamily.E) hk hQ hm

/-- `Ê_6` [DO, §1.3]: arms `0 → 1 → 6`, `2 → 3 → 6`, `4 → 5 → 6`. -/
def affE6 : Mat 7 := arrowsMat 7 [(0, 1), (1, 6), (2, 3), (3, 6), (4, 5), (5, 6)]
/-- `Ê_7` [DO, §1.3]: arms `0 → 7`, `1 → 2 → 3 → 7`, `4 → 5 → 6 → 7`. -/
def affE7 : Mat 8 := arrowsMat 8 [(0, 7), (1, 2), (2, 3), (3, 7), (4, 5), (5, 6), (6, 7)]
/-- `Ê_8` [DO, §1.3]: arms `0 → 8`, `1 → 2 → 8`, `3 → 4 → 5 → 6 → 7 → 8`. -/
def affE8 : Mat 9 := arrowsMat 9 [(0, 8), (1, 2), (2, 8), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]

lemma tp_of_mutEquiv_upper {B Q : Mat n} (hB : IsSkew B) (hQ : UpperLabelled Q) (hm : MutEquiv B Q) :
    IsTotallyProperQuiver B := by
  obtain ⟨ks, π, hks⟩ := hm.symm
  exact neville_thm_1_1 hB (mutationAcyclic_of_mutateSeq hQ.isAcyclic ks π hks)

/-- **[FN, Prop 16.12]**, types `E_k^{(1)}`: every quiver mutation equivalent to `Ê_6`, `Ê_7` or `Ê_8`
(orientations of the affine Dynkin diagrams) is totally proper. -/
theorem fn_prop_16_12_affineE :
    (∀ B : Mat 7, IsSkew B → MutEquiv B affE6 → IsTotallyProperQuiver B) ∧
    (∀ B : Mat 8, IsSkew B → MutEquiv B affE7 → IsTotallyProperQuiver B) ∧
    (∀ B : Mat 9, IsSkew B → MutEquiv B affE8 → IsTotallyProperQuiver B) :=
  ⟨fun B hB hm => tp_of_mutEquiv_upper hB (by unfold UpperLabelled affE6 arrowsMat; decide) hm,
   fun B hB hm => tp_of_mutEquiv_upper hB (by unfold UpperLabelled affE7 arrowsMat; decide) hm,
   fun B hB hm => tp_of_mutEquiv_upper hB (by unfold UpperLabelled affE8 arrowsMat; decide) hm⟩

/-! ### `X_6` and `X_7` -/

/-- `X_6` [DO, §3]: `A → D`, `B ⇒ E` (2 arrows), `C ⇒ A`, `D → C`, `D → B`, `E → D`, `F → D`
(vertices `A, …, F = 0, …, 5`). -/
def quivX6 : Mat 6 :=
  !![0, 0, -2, 1, 0, 0; 0, 0, 0, -1, 2, 0; 2, 0, 0, -1, 0, 0; -1, 1, 1, 0, -1, -1;
    0, -2, 0, 1, 0, 0; 0, 0, 0, 1, 0, 0]

/-- `X_7` [DO, §3]: the arrows of `X_6` without `F`, and `G → D`, `D → H`, `H ⇒ G`
(vertices `A, B, C, D, E, G, H = 0, …, 6`). -/
def quivX7 : Mat 7 :=
  !![0, 0, -2, 1, 0, 0, 0; 0, 0, 0, -1, 2, 0, 0; 2, 0, 0, -1, 0, 0, 0; -1, 1, 1, 0, -1, -1, 1;
    0, -2, 0, 1, 0, 0, 0; 0, 0, 0, 1, 0, 0, -2; 0, 0, 0, -1, 0, 2, 0]

/-- `μ_A μ_D X_6`. -/
def zX6 : Mat 6 :=
  !![0, -1, 1, 1, 0, 0; 1, 0, -1, 0, 1, -1; -1, 1, 0, 1, -1, -1; -1, 0, -1, 0, 1, 1;
    0, -1, 1, -1, 0, 0; 0, 1, 1, -1, 0, 0]

/-- `μ_A μ_D X_7`. -/
def zX7 : Mat 7 :=
  !![0, -1, 1, 1, 0, 0, -1; 1, 0, -1, 0, 1, -1, 0; -1, 1, 0, 1, -1, -1, 1; -1, 0, -1, 0, 1, 1, 0;
    0, -1, 1, -1, 0, 0, 1; 0, 1, 1, -1, 0, 0, -1; 1, 0, -1, 0, -1, 1, 0]

lemma zX6_eq : mutateSeq [3, 0] quivX6 = zX6 := by
  unfold quivX6 zX6; ext i j; fin_cases i <;> fin_cases j <;> decide

lemma zX7_eq : mutateSeq [3, 0] quivX7 = zX7 := by
  unfold quivX7 zX7; ext i j; fin_cases i <;> fin_cases j <;> decide

lemma inLambda_relabel {Z : Mat n} (π : Equiv.Perm (Fin n)) {o : Equiv.Perm (Fin n)}
    (h : InLambda (relabel π Z) o) : InLambda Z (o.trans π) := by
  intro ℓ w hw
  have hw' : IsChordlessCycle (relabel π Z) (fun i => π.symm (w i)) :=
    ⟨hw.three, fun i j e => hw.inj (π.symm.injective e), fun i => by simpa [relabel_apply] using hw.adj i,
      fun i j h1 h2 h3 => by simpa [relabel_apply] using hw.chordless i j h1 h2 h3⟩
  have := h ℓ _ hw'
  have e1 : wind (relabel π Z) o (fun i => π.symm (w i)) = wind Z (o.trans π) w := by
    simp [wind, relabel_apply, opos, Equiv.symm_trans_apply]
  have e2 : IsFwd (relabel π Z) (fun i => π.symm (w i)) ↔ IsFwd Z w := by
    simp [IsFwd, relabel_apply]
  have e3 : IsBwd (relabel π Z) (fun i => π.symm (w i)) ↔ IsBwd Z w := by
    simp [IsBwd, relabel_apply]
  rw [e1] at this
  simp only [e2, e3] at this
  exact this

lemma wind_four (B : Mat n) (o : Equiv.Perm (Fin n)) (w : Fin 4 → Fin n) :
    wind B o w = eta B o (w 0) (w 1) + eta B o (w 1) (w 2) + eta B o (w 2) (w 3) +
      eta B o (w 3) (w 0) := by
  rw [wind_eq_sum_eta, Fin.sum_univ_four]; rfl

lemma zX6_skew : IsSkew zX6 := by unfold IsSkew zX6; decide
/-- No order of `zX6` lies in `Λ`: the five chordless cycles `(0,2,1)`, `(1,4,2)`, `(2,3,4)` (oriented)
and `(0,2,3)`, `(0,1,4,3)` (not oriented) cover every arrow twice ([FN, Cor 16.9]). -/
lemma zX6_not_lambda (o : Equiv.Perm (Fin 6)) : ¬ InLambda zX6 o := by
  intro hΛ
  have cT1 : IsChordlessCycle zX6 (![0, 2, 1] : Fin 3 → Fin 6) :=
    ⟨by norm_num, by decide, by simp only [finRotate_apply]; unfold zX6; decide,
      by simp only [finRotate_apply]; unfold zX6; decide⟩
  have wT1 := hΛ 3 _ cT1
  rw [if_pos (by unfold IsFwd; simp only [finRotate_apply]; unfold zX6; decide)] at wT1
  rw [wind_three] at wT1
  have cT2 : IsChordlessCycle zX6 (![1, 4, 2] : Fin 3 → Fin 6) :=
    ⟨by norm_num, by decide, by simp only [finRotate_apply]; unfold zX6; decide,
      by simp only [finRotate_apply]; unfold zX6; decide⟩
  have wT2 := hΛ 3 _ cT2
  rw [if_pos (by unfold IsFwd; simp only [finRotate_apply]; unfold zX6; decide)] at wT2
  rw [wind_three] at wT2
  have cT3 : IsChordlessCycle zX6 (![2, 3, 4] : Fin 3 → Fin 6) :=
    ⟨by norm_num, by decide, by simp only [finRotate_apply]; unfold zX6; decide,
      by simp only [finRotate_apply]; unfold zX6; decide⟩
  have wT3 := hΛ 3 _ cT3
  rw [if_pos (by unfold IsFwd; simp only [finRotate_apply]; unfold zX6; decide)] at wT3
  rw [wind_three] at wT3
  have cU1 : IsChordlessCycle zX6 (![0, 2, 3] : Fin 3 → Fin 6) :=
    ⟨by norm_num, by decide, by simp only [finRotate_apply]; unfold zX6; decide,
      by simp only [finRotate_apply]; unfold zX6; decide⟩
  have wU1 := hΛ 3 _ cU1
  rw [if_neg (by unfold IsFwd; simp only [finRotate_apply]; unfold zX6; decide),
    if_neg (by unfold IsBwd; simp only [finRotate_apply]; unfold zX6; decide)] at wU1
  rw [wind_three] at wU1
  have cU2 : IsChordlessCycle zX6 (![0, 1, 4, 3] : Fin 4 → Fin 6) :=
    ⟨by norm_num, by decide, by simp only [finRotate_apply]; unfold zX6; decide,
      by simp only [finRotate_apply]; unfold zX6; decide⟩
  have wU2 := hΛ 4 _ cU2
  rw [if_neg (by unfold IsFwd; simp only [finRotate_apply]; unfold zX6; decide),
    if_neg (by unfold IsBwd; simp only [finRotate_apply]; unfold zX6; decide)] at wU2
  rw [wind_four] at wU2
  have a1 := eta_anti zX6_skew o 1 0
  have a2 := eta_anti zX6_skew o 3 4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at wT1 wT2 wT3 wU1 wU2
  linarith

lemma zX7_skew : IsSkew zX7 := by unfold IsSkew zX7; decide
/-- No order of `zX7` lies in `Λ`: the five chordless cycles `(0,2,1)`, `(1,4,2)`, `(2,3,4)` (oriented)
and `(0,2,3)`, `(0,1,4,3)` (not oriented) cover every arrow twice ([FN, Cor 16.9]). -/
lemma zX7_not_lambda (o : Equiv.Perm (Fin 7)) : ¬ InLambda zX7 o := by
  intro hΛ
  have cT1 : IsChordlessCycle zX7 (![0, 2, 1] : Fin 3 → Fin 7) :=
    ⟨by norm_num, by decide, by simp only [finRotate_apply]; unfold zX7; decide,
      by simp only [finRotate_apply]; unfold zX7; decide⟩
  have wT1 := hΛ 3 _ cT1
  rw [if_pos (by unfold IsFwd; simp only [finRotate_apply]; unfold zX7; decide)] at wT1
  rw [wind_three] at wT1
  have cT2 : IsChordlessCycle zX7 (![1, 4, 2] : Fin 3 → Fin 7) :=
    ⟨by norm_num, by decide, by simp only [finRotate_apply]; unfold zX7; decide,
      by simp only [finRotate_apply]; unfold zX7; decide⟩
  have wT2 := hΛ 3 _ cT2
  rw [if_pos (by unfold IsFwd; simp only [finRotate_apply]; unfold zX7; decide)] at wT2
  rw [wind_three] at wT2
  have cT3 : IsChordlessCycle zX7 (![2, 3, 4] : Fin 3 → Fin 7) :=
    ⟨by norm_num, by decide, by simp only [finRotate_apply]; unfold zX7; decide,
      by simp only [finRotate_apply]; unfold zX7; decide⟩
  have wT3 := hΛ 3 _ cT3
  rw [if_pos (by unfold IsFwd; simp only [finRotate_apply]; unfold zX7; decide)] at wT3
  rw [wind_three] at wT3
  have cU1 : IsChordlessCycle zX7 (![0, 2, 3] : Fin 3 → Fin 7) :=
    ⟨by norm_num, by decide, by simp only [finRotate_apply]; unfold zX7; decide,
      by simp only [finRotate_apply]; unfold zX7; decide⟩
  have wU1 := hΛ 3 _ cU1
  rw [if_neg (by unfold IsFwd; simp only [finRotate_apply]; unfold zX7; decide),
    if_neg (by unfold IsBwd; simp only [finRotate_apply]; unfold zX7; decide)] at wU1
  rw [wind_three] at wU1
  have cU2 : IsChordlessCycle zX7 (![0, 1, 4, 3] : Fin 4 → Fin 7) :=
    ⟨by norm_num, by decide, by simp only [finRotate_apply]; unfold zX7; decide,
      by simp only [finRotate_apply]; unfold zX7; decide⟩
  have wU2 := hΛ 4 _ cU2
  rw [if_neg (by unfold IsFwd; simp only [finRotate_apply]; unfold zX7; decide),
    if_neg (by unfold IsBwd; simp only [finRotate_apply]; unfold zX7; decide)] at wU2
  rw [wind_four] at wU2
  have a1 := eta_anti zX7_skew o 1 0
  have a2 := eta_anti zX7_skew o 3 4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at wT1 wT2 wT3 wU1 wU2
  omega

lemma not_tp_of_mutEquiv {B Q Z : Mat n} (hB : IsSkew B) (hm : MutEquiv B Q) (ks : List (Fin n))
    (hZ : mutateSeq ks Q = Z) (hΛ : ∀ o, ¬ InLambda Z o) : ¬ IsTotallyProperQuiver B := by
  rintro ⟨o, ho⟩
  obtain ⟨ls, π, hls⟩ := hm
  obtain ⟨o', -, htp⟩ := TotallyProper.exists_mutateSeq hB ho (ls ++ ks.map π.symm)
  rw [mutateSeq_append, hls, ← relabel_mutateSeq] at htp
  have hmap : (ks.map π.symm).map π = ks := by simp [List.map_map]
  rw [hmap, hZ] at htp
  have hsk : IsSkew (relabel π Z) := by
    have : IsSkew (mutateSeq (ls ++ ks.map π.symm) B) := mutateSeq_isSkew _ hB
    rwa [mutateSeq_append, hls, ← relabel_mutateSeq, hmap, hZ] at this
  exact hΛ _ (inLambda_relabel π (fn_cor_14_10 hsk htp))

/-- **[FN, Prop 16.12]**, type `X_6`: no quiver mutation equivalent to `X_6` is totally proper. -/
theorem fn_prop_16_12_X6 {B : Mat 6} (hB : IsSkew B) (hm : MutEquiv B quivX6) :
    ¬ IsTotallyProperQuiver B :=
  not_tp_of_mutEquiv hB hm [3, 0] zX6_eq zX6_not_lambda

/-- **[FN, Prop 16.12]**, type `X_7`: no quiver mutation equivalent to `X_7` is totally proper. -/
theorem fn_prop_16_12_X7 {B : Mat 7} (hB : IsSkew B) (hm : MutEquiv B quivX7) :
    ¬ IsTotallyProperQuiver B :=
  not_tp_of_mutEquiv hB hm [3, 0] zX7_eq zX7_not_lambda

/-! ### The once-punctured annulus ([FN, Prop 16.10], case of one marked point on each boundary) -/

/-- The quiver of [FN, Fig. 16.1] (a triangulation of a once-punctured annulus with one marked point on
each boundary component): `a → c`, `a → b`, `b → c`, `b → d`, `c → e`, `d → a`, `d → e`, `e → b`
(`a, …, e = 0, …, 4`). -/
def quivAnn : Mat 5 := arrowsMat 5 [(0, 2), (0, 1), (1, 2), (1, 3), (2, 4), (3, 0), (3, 4), (4, 1)]

lemma quivAnn_skew : IsSkew quivAnn := by unfold IsSkew quivAnn arrowsMat; decide

/-- The five chordless cycles `(a,b,d)`, `(b,d,e)`, `(b,c,e)` (oriented), `(a,b,c)`, `(a,c,e,d)`
(not oriented) cover every arrow twice [FN, proof of Prop 16.10]; hence no order lies in `Λ`. -/
lemma quivAnn_not_lambda (o : Equiv.Perm (Fin 5)) : ¬ InLambda quivAnn o := by
  intro hΛ
  have cT1 : IsChordlessCycle quivAnn (![0, 1, 3] : Fin 3 → Fin 5) :=
    ⟨by norm_num, by decide, by simp only [finRotate_apply]; unfold quivAnn arrowsMat; decide,
      by simp only [finRotate_apply]; unfold quivAnn arrowsMat; decide⟩
  have wT1 := hΛ 3 _ cT1
  rw [if_pos (by unfold IsFwd; simp only [finRotate_apply]; unfold quivAnn arrowsMat; decide)] at wT1
  rw [wind_three] at wT1
  have cT2 : IsChordlessCycle quivAnn (![1, 3, 4] : Fin 3 → Fin 5) :=
    ⟨by norm_num, by decide, by simp only [finRotate_apply]; unfold quivAnn arrowsMat; decide,
      by simp only [finRotate_apply]; unfold quivAnn arrowsMat; decide⟩
  have wT2 := hΛ 3 _ cT2
  rw [if_pos (by unfold IsFwd; simp only [finRotate_apply]; unfold quivAnn arrowsMat; decide)] at wT2
  rw [wind_three] at wT2
  have cT3 : IsChordlessCycle quivAnn (![1, 2, 4] : Fin 3 → Fin 5) :=
    ⟨by norm_num, by decide, by simp only [finRotate_apply]; unfold quivAnn arrowsMat; decide,
      by simp only [finRotate_apply]; unfold quivAnn arrowsMat; decide⟩
  have wT3 := hΛ 3 _ cT3
  rw [if_pos (by unfold IsFwd; simp only [finRotate_apply]; unfold quivAnn arrowsMat; decide)] at wT3
  rw [wind_three] at wT3
  have cU1 : IsChordlessCycle quivAnn (![0, 1, 2] : Fin 3 → Fin 5) :=
    ⟨by norm_num, by decide, by simp only [finRotate_apply]; unfold quivAnn arrowsMat; decide,
      by simp only [finRotate_apply]; unfold quivAnn arrowsMat; decide⟩
  have wU1 := hΛ 3 _ cU1
  rw [if_neg (by unfold IsFwd; simp only [finRotate_apply]; unfold quivAnn arrowsMat; decide),
    if_neg (by unfold IsBwd; simp only [finRotate_apply]; unfold quivAnn arrowsMat; decide)] at wU1
  rw [wind_three] at wU1
  have cU2 : IsChordlessCycle quivAnn (![0, 2, 4, 3] : Fin 4 → Fin 5) :=
    ⟨by norm_num, by decide, by simp only [finRotate_apply]; unfold quivAnn arrowsMat; decide,
      by simp only [finRotate_apply]; unfold quivAnn arrowsMat; decide⟩
  have wU2 := hΛ 4 _ cU2
  rw [if_neg (by unfold IsFwd; simp only [finRotate_apply]; unfold quivAnn arrowsMat; decide),
    if_neg (by unfold IsBwd; simp only [finRotate_apply]; unfold quivAnn arrowsMat; decide)] at wU2
  rw [wind_four] at wU2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at wT1 wT2 wT3 wU1 wU2
  have a1 := eta_anti quivAnn_skew o 1 0
  have a2 := eta_anti quivAnn_skew o 2 0
  have a3 := eta_anti quivAnn_skew o 3 0
  have a4 := eta_anti quivAnn_skew o 4 2
  have a5 := eta_anti quivAnn_skew o 3 4
  have a6 := eta_anti quivAnn_skew o 1 3
  have a7 := eta_anti quivAnn_skew o 2 1
  have a8 := eta_anti quivAnn_skew o 4 1
  omega

/-- **[FN, Prop 16.10]**, for the once-punctured annulus with one marked point on each boundary
component: no quiver mutation equivalent to the quiver `quivAnn` of a triangulation of this surface is
totally proper. (The general statement of [FN, Prop 16.10], for all numbers of marked points, is reduced
in [FN] to this case using the geometry of triangulated surfaces, which is not formalized here.) -/
theorem fn_prop_16_10_annulus11 {B : Mat 5} (hB : IsSkew B) (hm : MutEquiv B quivAnn) :
    ¬ IsTotallyProperQuiver B :=
  not_tp_of_mutEquiv hB hm [] rfl quivAnn_not_lambda

end QuiverMutation.COQ2
