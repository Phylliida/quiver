import QuiverMutation.QP.SplitUnique
import QuiverMutation.QP.Canonical

/-!
# DWZ I, §4 in DWZ's own setting (condition (4.2) imposed)

DWZ Def. 4.1 requires of a QP that no two cyclically equivalent cyclic paths occur in `S` (condition (4.2),
`NoCycRepeats`). The generalized results (`GQP.exists_split`, `GQP.split_unique`, `GRightEquiv.cancel_trivial`) do not
need it; here they are restated with (4.2) imposed on all QPs involved (the outputs are normalized by `canon`), and
with DWZ's trivial arrow span `A_triv = ∂S⁽²⁾` (DWZ (4.6)).

All statements are graded (AO §6.3); DWZ's ungraded statements are the case of the zero grading, where every
right-equivalence is graded.
-/

namespace QuiverMutation.QP

open Finset Quiv CPA SubstData Path

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k] {G : Type} [AddCommGroup G] [DecidableEq G]

namespace CPA

variable {Q : Quiv V}

/-- DWZ (4.6): the trivial arrow span `A_triv = ∂S⁽²⁾ = span {∂_a S⁽²⁾}`. -/
noncomputable def trivSpan (S : CPA Q k) : Submodule k (CPA Q k) :=
  Submodule.span k (Set.range fun a => cder a (lenComp 2 S))

lemma lenComp_one_cder (a : Q.Arr) (S : CPA Q k) : lenComp 1 (cder a S) = cder a (lenComp 2 S) := by
  ext q
  simp only [coeff_lenComp, coeff_cder]
  split_ifs with h1 h2 h2
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [if_pos (by rw [len_iterate, len_cons, h1])]
  · rfl
  · refine (Finset.sum_eq_zero fun r _ => ?_).symm
    rw [if_neg (by rw [len_iterate, len_cons]; omega)]
  · rfl

/-- The constant part `Σ_i w(e_i) e_i`. -/
lemma sub_const_mem_M_one (w : CPA Q k) :
    w - ∑ i, w.coeff (Path.vtx i) • ev i ∈ (M 1 : Submodule k (CPA Q k)) := by
  rw [mem_M_one_iff]
  intro l
  simp only [coeff_sub, coeff_sum, coeff_smul, ev, coeff_single, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single l]
  · simp
  · intro i _ hi; rw [if_neg]; intro h; exact hi (congrArg Path.hd h).symm
  · simp

/-- For `S ∈ 𝔪²`, the degree-one part of `J(S)` is DWZ's trivial arrow span `∂S⁽²⁾`. -/
theorem Dsp_eq_trivSpan {S : CPA Q k} (hS : S ∈ (M 2 : Submodule k (CPA Q k))) : Dsp S = trivSpan S := by
  set W := trivSpan S
  have hWev : ∀ (i : V) w, w ∈ W → ev i * w ∈ W := by
    intro i w hw
    refine Submodule.span_induction (p := fun w _ => ev i * w ∈ W) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨a, rfl⟩
      show ev i * cder a (lenComp 2 S) ∈ W
      have hc := ((isCorner_cder a S).lenComp 1)
      rw [lenComp_one_cder] at hc
      rw [isCorner_iff] at hc
      by_cases hi : i = Q.tl a
      · subst hi; rw [← hc, ← mul_assoc, ← mul_assoc, ev_mul_ev, if_pos rfl, hc]
        exact Submodule.subset_span ⟨a, rfl⟩
      · rw [← hc, ← mul_assoc, ← mul_assoc, ev_mul_ev, if_neg hi, zero_mul, zero_mul]
        exact Submodule.zero_mem _
    · show ev i * 0 ∈ W
      rw [mul_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      show ev i * (x + y) ∈ W
      rw [mul_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      show ev i * (c • x) ∈ W
      rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  have hWev' : ∀ (i : V) w, w ∈ W → w * ev i ∈ W := by
    intro i w hw
    refine Submodule.span_induction (p := fun w _ => w * ev i ∈ W) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨a, rfl⟩
      show cder a (lenComp 2 S) * ev i ∈ W
      have hc := ((isCorner_cder a S).lenComp 1)
      rw [lenComp_one_cder] at hc
      rw [isCorner_iff] at hc
      by_cases hi : i = Q.hd a
      · subst hi; rw [← hc, mul_assoc, ev_mul_ev, if_pos rfl, hc]
        exact Submodule.subset_span ⟨a, rfl⟩
      · rw [← hc, mul_assoc, ev_mul_ev, if_neg (Ne.symm hi), mul_zero]
        exact Submodule.zero_mem _
    · show 0 * ev i ∈ W
      rw [zero_mul]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      show (x + y) * ev i ∈ W
      rw [add_mul]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      show (c • x) * ev i ∈ W
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  -- the closed ideal `{z ∈ 𝔪 | z⁽¹⁾ ∈ W}`
  have hl : ∀ w z : CPA Q k, z ∈ (M 1 : Submodule k (CPA Q k)) →
      lenComp 1 (w * z) = ∑ i, w.coeff (Path.vtx i) • (ev i * lenComp 1 z) := by
    intro w z hz
    have h1 : (w - ∑ i, w.coeff (Path.vtx i) • ev i) * z ∈ (M 2 : Submodule k (CPA Q k)) :=
      mul_mem_M (sub_const_mem_M_one w) hz
    have h2 := lenComp_eq_zero_of_mem (n := 1) h1
    rw [sub_mul, lenComp_sub, sub_eq_zero] at h2
    rw [h2, Finset.sum_mul]
    change lenCompLin 1 (∑ i, w.coeff (Path.vtx i) • ev i * z) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc]
    show lenCompLin 1 (w.coeff (Path.vtx i) • (ev i * z)) = w.coeff (Path.vtx i) • (ev i * lenComp 1 z)
    rw [map_smul]; congr 1
    ext p; simp only [lenCompLin, LinearMap.coe_mk, AddHom.coe_mk, coeff_lenComp, coeff_ev_mul]
    split_ifs <;> rfl
  have hr : ∀ w z : CPA Q k, z ∈ (M 1 : Submodule k (CPA Q k)) →
      lenComp 1 (z * w) = ∑ i, w.coeff (Path.vtx i) • (lenComp 1 z * ev i) := by
    intro w z hz
    have h1 : z * (w - ∑ i, w.coeff (Path.vtx i) • ev i) ∈ (M 2 : Submodule k (CPA Q k)) := by
      have := mul_mem_M hz (sub_const_mem_M_one w); simpa using this
    have h2 := lenComp_eq_zero_of_mem (n := 1) h1
    rw [mul_sub, lenComp_sub, sub_eq_zero] at h2
    rw [h2, Finset.mul_sum]
    change lenCompLin 1 (∑ i, z * (w.coeff (Path.vtx i) • ev i)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm]
    show lenCompLin 1 (w.coeff (Path.vtx i) • (z * ev i)) = w.coeff (Path.vtx i) • (lenComp 1 z * ev i)
    rw [map_smul]; congr 1
    ext p; simp only [lenCompLin, LinearMap.coe_mk, AddHom.coe_mk, coeff_lenComp, coeff_mul_ev]
    split_ifs <;> rfl
  let I : TwoSidedIdeal (CPA Q k) := TwoSidedIdeal.mk'
    {z | z ∈ (M 1 : Submodule k (CPA Q k)) ∧ lenComp 1 z ∈ W} ⟨Submodule.zero_mem _, by
      rw [show lenComp 1 (0 : CPA Q k) = 0 from map_zero (lenCompLin 1)]; exact Submodule.zero_mem _⟩
    (fun {x y} hx hy => ⟨Submodule.add_mem _ hx.1 hy.1, by rw [lenComp_add]; exact Submodule.add_mem _ hx.2 hy.2⟩)
    (fun {x} hx => ⟨Submodule.neg_mem _ hx.1, by
      rw [show lenComp 1 (-x) = -lenComp 1 x from map_neg (lenCompLin 1) x]; exact Submodule.neg_mem _ hx.2⟩)
    (fun {x y} hy => ⟨mul_mem_M_left _ hy.1, by
      rw [hl x y hy.1]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hWev i _ hy.2)⟩)
    (fun {x y} hx => ⟨mul_mem_M_right _ hx.1, by
      rw [hr y x hx.1]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hWev' i _ hx.2)⟩)
  have hmemI : ∀ z, z ∈ I ↔ z ∈ (M 1 : Submodule k (CPA Q k)) ∧ lenComp 1 z ∈ W := fun z => by
    simp [I, TwoSidedIdeal.mem_mk']
  have hIc : IsClosedSet (I : Set (CPA Q k)) := by
    intro z hz
    obtain ⟨u, hu, hzu⟩ := hz 2
    rw [SetLike.mem_coe, hmemI] at hu ⊢
    have h1 : z = u + (z - u) := by abel
    refine ⟨by rw [h1]; exact Submodule.add_mem _ hu.1 (M_anti (by norm_num) hzu), ?_⟩
    have h2 := lenComp_eq_zero_of_mem (n := 1) hzu
    rw [lenComp_sub, sub_eq_zero] at h2
    rw [h2]; exact hu.2
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    have := jac_le_of hIc (fun a => (hmemI _).mpr ⟨cder_mem_M_of (n := 1) hS a,
      by rw [lenComp_one_cder]; exact Submodule.subset_span ⟨a, rfl⟩⟩) hv
    exact ((hmemI _).mp this).2
  · show Submodule.span k (Set.range fun a => cder a (lenComp 2 S)) ≤ _
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact ⟨cder a S, cder_mem_jac S a, lenComp_one_cder a S⟩

end CPA

variable {r : G}

/-- `tdim P i j g` is the dimension of the block (arrows `i → j`, degree `g`) of DWZ's trivial arrow span
`A_triv = ∂S⁽²⁾`. -/
theorem tdim_eq_finrank_trivSpan (P : GQP V k G r) (i j : V) (g : G) :
    tdim P i j g = Module.finrank k ((trivSpan P.S).map (blkLin P.d i j g)) := by
  rw [tdim, Dsp_eq_trivSpan (P.isPot.mem_M_two P.noLoops)]

/-- The QP `(A, canon S)`: the canonical representative of `S`, satisfying DWZ (4.2). -/
noncomputable def GQP.canonize (P : GQP V k G r) : GQP V k G r :=
  P.repot (canon P.S) (canon_isPot P.isPot) (canon_homog P.homog)

lemma GQP.canonize_noCycRepeats (P : GQP V k G r) : NoCycRepeats P.canonize.S := canon_noCycRepeats _

lemma GQP.rightEquiv_canonize (P : GQP V k G r) : GRightEquiv P P.canonize :=
  ⟨AlgEquiv.refl, fun _ => rfl, fun _ _ h => h, (canon_cycEquiv P.isPot).symm⟩

lemma canon_zero {Q : Quiv V} : canon (0 : CPA Q k) = 0 := by
  ext q; simp [canon, pushF]

lemma GQP.IsTrivial.canonize {P : GQP V k G r} (h : P.IsTrivial) : P.canonize.IsTrivial := by
  refine ⟨?_, ?_⟩
  · show lenComp 2 (canon P.S) = canon P.S
    rw [canon_lenComp, h.1]
  · show Submodule.span k (Set.range fun a => cder a (canon P.S)) = _
    rw [show (fun a => cder a (canon P.S)) = fun a => cder a P.S from
      funext fun a => cder_eq_of_cycEquiv (canon_cycEquiv P.isPot) a]
    exact h.2

lemma GQP.IsReduced.canonize {P : GQP V k G r} (h : P.IsReduced) : P.canonize.IsReduced := by
  show lenComp 2 (canon P.S) = 0
  rw [canon_lenComp, h, canon_zero]

/-- **DWZ Theorem 4.6 (Splitting Theorem)**, AO Theorem 6.6 (graded), in DWZ's setting: for every QP `(A, S)`
satisfying (4.1), (4.2) there are a trivial QP `(A_triv, S_triv)` and a reduced QP `(A_red, S_red)`, both satisfying
(4.2), with `(A, S) ≅ (A_triv, S_triv) ⊕ (A_red, S_red)`, where the number of arrows `i → j` of degree `g` of the
trivial part is the dimension of the corresponding block of the trivial arrow span `A_triv = ∂S⁽²⁾` (DWZ (4.6));
furthermore, the right-equivalence classes of the trivial and of the reduced part are determined by the
right-equivalence class of `(A, S)`. -/
theorem GQP.splitting_theorem (P : GQP V k G r) (_h42 : NoCycRepeats P.S) :
    (∃ Pt Pr : GQP V k G r, Pt.IsTrivial ∧ Pr.IsReduced ∧ NoCycRepeats Pt.S ∧ NoCycRepeats Pr.S ∧
      (∀ i j g, (gArrows Pt.Q Pt.d i j).count g = Module.finrank k ((trivSpan P.S).map (blkLin P.d i j g))) ∧
      GRightEquiv P (Pt.sum Pr)) ∧
    (∀ Pt Pr Pt' Pr' : GQP V k G r, Pt.IsTrivial → Pr.IsReduced → Pt'.IsTrivial → Pr'.IsReduced →
      NoCycRepeats Pt.S → NoCycRepeats Pr.S → NoCycRepeats Pt'.S → NoCycRepeats Pr'.S →
      GRightEquiv P (Pt.sum Pr) → GRightEquiv P (Pt'.sum Pr') → GRightEquiv Pt Pt' ∧ GRightEquiv Pr Pr') := by
  refine ⟨?_, fun Pt Pr Pt' Pr' h1 h2 h3 h4 _ _ _ _ e e' => GQP.split_unique' h1 h2 h3 h4 e e'⟩
  obtain ⟨Pt, Pr, hPt, hPr, e⟩ := P.exists_split
  refine ⟨Pt.canonize, Pr.canonize, hPt.canonize, hPr.canonize, Pt.canonize_noCycRepeats,
    Pr.canonize_noCycRepeats, fun i j g => ?_, e.trans (Pt.rightEquiv_canonize.sum Pr.rightEquiv_canonize)⟩
  rw [← tdim_eq_finrank_trivSpan, tdim_eq_of_rightEquiv e, tdim_sum hPt hPr]
  rfl

/-- **DWZ Proposition 4.9** in DWZ's setting: let `(A, S)`, `(A, S')` be reduced QPs and `(C, T)` a trivial QP (all
satisfying (4.2)). If `(A ⊕ C, S + T)` is right-equivalent to `(A ⊕ C, S' + T)` then `(A, S)` is right-equivalent to
`(A, S')`. (Graded version: AO §6.3.) -/
theorem GQP.cancel_trivial_DWZ {T P : GQP V k G r} (hT : T.IsTrivial) (_hP : P.IsReduced) {S' : CPA P.Q k}
    (hS'p : S'.IsPot) (hS'g : IsHomog P.d r S') (hS'r : lenComp 2 S' = 0) (_h1 : NoCycRepeats P.S)
    (_h2 : NoCycRepeats S') (_h3 : NoCycRepeats T.S)
    (h : GRightEquiv (P.sum T) ((P.repot S' hS'p hS'g).sum T)) : GRightEquiv P (P.repot S' hS'p hS'g) :=
  GRightEquiv.cancel_trivial hT hS'p hS'g hS'r
    ((GRightEquiv.sum_comm _ _).trans (h.trans (GRightEquiv.sum_comm _ _)))

end QuiverMutation.QP
