import QuiverMutation.QP.Cancel

/-!
# The trivial arrow span is a right-equivalence invariant (DWZ I, (4.6) and Thm 4.6)

For a graded QP `P` let `D(P) ⊆ A` be the degree-one part of the Jacobian ideal `J(S)` (for `S ∈ 𝔪²` this is DWZ's
trivial arrow span `A_triv = ∂S⁽²⁾`), and `tdim P i j g` the dimension of its block of arrows `i → j` of degree
`g`. Then:
* `tdim_eq_of_rightEquiv`: `tdim` is invariant under graded right-equivalence (via DWZ Prop. 3.7);
* `tdim_sum`: for `P = Pt ⊕ Pr` with `Pt` trivial and `Pr` reduced, `tdim P i j g` is the number of arrows
  `i → j` of degree `g` of `Pt`.
-/

namespace QuiverMutation.QP

open Finset Quiv CPA SubstData Path

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k] {G : Type} [AddCommGroup G] [DecidableEq G]

namespace CPA

variable {Q Q' : Quiv V}

/-- `lenComp n` as a linear map. -/
noncomputable def lenCompLin (n : ℕ) : CPA Q k →ₗ[k] CPA Q k where
  toFun := lenComp n
  map_add' f g := lenComp_add n f g
  map_smul' c f := by ext p; simp only [coeff_lenComp, coeff_smul, RingHom.id_apply]; split_ifs <;> simp

lemma lenComp_eq_zero_of_mem {n : ℕ} {f : CPA Q k} (hf : f ∈ (M (n + 1) : Submodule k (CPA Q k))) :
    lenComp n f = 0 := by
  ext p; simp only [coeff_lenComp, coeff_zero]; split_ifs with h
  · exact hf p (by omega)
  · rfl

/-- The degree-one part of `x(z)`, `z ∈ 𝔪`, only depends on the degree-one part of `z`. -/
lemma lenComp_one_hom (x : SubstData Q Q' k) {z : CPA Q k} (hz : z ∈ (M 1 : Submodule k (CPA Q k))) :
    lenComp 1 (x.hom z) = lenComp 1 (x.hom (lenComp 1 z)) := by
  have h := lenComp_eq_zero_of_mem (n := 1) (x.hom_mem (sub_lenComp_mem hz))
  rw [map_sub, lenComp_sub, sub_eq_zero] at h
  exact h

/-- The degree-one part is a linear combination of arrows. -/
lemma lenComp_one_eq_sum (z : CPA Q k) : lenComp 1 z = ∑ a, z.coeff (Path.ofArr a) • arr a := by
  ext p
  simp only [coeff_lenComp, coeff_sum, coeff_smul, arr, coeff_single, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · obtain ⟨a, rfl⟩ := Path.eq_ofArr_of_len_one h
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; rw [if_neg]; intro hab; exact hb (Path.ofArr_injective hab).symm
    · simp
  · symm; refine Finset.sum_eq_zero fun a _ => ?_; rw [if_neg]; rintro rfl; exact h (len_ofArr a)

lemma lenComp_one_arr (b : Q.Arr) : lenComp 1 (arr b : CPA Q k) = arr b := by
  ext p
  by_cases hp : p = Path.ofArr b
  · subst hp; simp
  · simp [arr, coeff_single, hp]

lemma lenComp_one_mem_span (z : CPA Q k) :
    lenComp 1 z ∈ Submodule.span k (Set.range (arr : Q.Arr → CPA Q k)) := by
  rw [lenComp_one_eq_sum]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

lemma linearIndependent_arr : LinearIndependent k (arr : Q.Arr → CPA Q k) := by
  rw [linearIndependent_iff']
  intro s g hg a ha
  have := congrArg (fun F => CPA.coeff F (Path.ofArr a)) hg
  simp only [coeff_sum, coeff_smul, coeff_arr_ofArr, smul_eq_mul, mul_ite, mul_one, mul_zero, coeff_zero,
    Finset.sum_ite_eq', ha, if_true] at this
  exact this

variable {d : Q.Arr → G} {d' : Q'.Arr → G}

/-- The block projection onto the paths `i → j` (source `i`, target `j`) of degree `g`. -/
noncomputable def blkLin (d : Q.Arr → G) (i j : V) (g : G) : CPA Q k →ₗ[k] CPA Q k :=
  LinearMap.mulLeft k (ev j) ∘ₗ LinearMap.mulRight k (ev i) ∘ₗ homCompLin d g

lemma blkLin_apply (i j : V) (g : G) (z : CPA Q k) : blkLin d i j g z = ev j * (homComp d g z * ev i) := rfl

lemma coeff_blkLin (i j : V) (g : G) (z : CPA Q k) (p : Path Q) :
    (blkLin d i j g z).coeff p = if p.hd = j ∧ p.tl = i ∧ p.deg d = g then z.coeff p else 0 := by
  rw [blkLin_apply, coeff_ev_mul, coeff_mul_ev, coeff_homComp]
  by_cases h1 : p.hd = j <;> by_cases h2 : p.tl = i <;> by_cases h3 : p.deg d = g <;> simp [h1, h2, h3]

lemma lenComp_blkLin (n : ℕ) (i j : V) (g : G) (z : CPA Q k) :
    lenComp n (blkLin d i j g z) = blkLin d i j g (lenComp n z) := by
  ext p; simp only [coeff_lenComp, coeff_blkLin]; split_ifs <;> rfl

lemma blkLin_arr (i j : V) (g : G) (b : Q.Arr) :
    blkLin d i j g (arr b : CPA Q k) = if Q.tl b = i ∧ Q.hd b = j ∧ d b = g then arr b else 0 := by
  ext p
  rw [coeff_blkLin]
  by_cases hp : p = Path.ofArr b
  · subst hp
    simp only [Path.deg_ofArr]
    by_cases h : Q.tl b = i ∧ Q.hd b = j ∧ d b = g
    · rw [if_pos h, if_pos ⟨h.2.1, h.1, h.2.2⟩]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.2.1, h'.1, h'.2.2⟩)]; rfl
  · have : (arr b : CPA Q k).coeff p = 0 := by simp [arr, coeff_single, hp]
    split_ifs <;> simp [this]

lemma hom_blkLin {x : SubstData Q Q' k} (hx : x.IsGraded d d') (i j : V) (g : G) (z : CPA Q k) :
    x.hom (blkLin d i j g z) = blkLin d' i j g (x.hom z) := by
  rw [blkLin_apply, blkLin_apply, map_mul, map_mul, x.hom_ev, x.hom_ev, hx.hom_homComp]

/-- The degree-one part of the Jacobian ideal (for `S ∈ 𝔪²`: the trivial arrow span `∂S⁽²⁾`, DWZ (4.6)). -/
noncomputable def Dsp (S : CPA Q k) : Submodule k (CPA Q k) := (idealSub (jac S)).map (lenCompLin 1)

lemma mem_Dsp {S : CPA Q k} {w : CPA Q k} : w ∈ Dsp S ↔ ∃ v ∈ jac S, lenComp 1 v = w := Iff.rfl

end CPA

variable {r : G}

/-- `tdim P i j g`: the dimension of the block `i → j`, degree `g`, of the trivial arrow span of `P`. -/
noncomputable def tdim (P : GQP V k G r) (i j : V) (g : G) : ℕ :=
  Module.finrank k ((Dsp P.S).map (blkLin P.d i j g))

lemma blk_Dsp_le_span (P : GQP V k G r) (i j : V) (g : G) :
    (Dsp P.S).map (blkLin P.d i j g) ≤ Submodule.span k (Set.range (arr : P.Q.Arr → CPA P.Q k)) := by
  rintro _ ⟨u, ⟨v, _, rfl⟩, rfl⟩
  show blkLin P.d i j g (lenComp 1 v) ∈ _
  rw [← lenComp_blkLin]; exact lenComp_one_mem_span _

instance (P : GQP V k G r) (i j : V) (g : G) : Module.Finite k ((Dsp P.S).map (blkLin P.d i j g)) :=
  haveI : FiniteDimensional k (Submodule.span k (Set.range (arr : P.Q.Arr → CPA P.Q k))) :=
    FiniteDimensional.span_of_finite k (Set.finite_range _)
  Submodule.finiteDimensional_of_le (blk_Dsp_le_span P i j g)

/-- **Invariance of the trivial arrow span** (DWZ, proof of Thm 4.6): `tdim` is a graded right-equivalence
invariant. -/
theorem tdim_eq_of_rightEquiv {P P' : GQP V k G r} (h : GRightEquiv P P') (i j : V) (g : G) :
    tdim P i j g = tdim P' i j g := by
  obtain ⟨x, y, hxy, hyx, hxg, hyg, hc⟩ := h.data
  have h1 : x.hom.comp y.hom = AlgHom.id k (CPA P'.Q k) := by rw [← comp_hom, hxy, id_hom]
  have h2 : y.hom.comp x.hom = AlgHom.id k (CPA P.Q k) := by rw [← comp_hom, hyx, id_hom]
  have hxy' : ∀ u, x.hom (y.hom u) = u := fun u => by rw [← AlgHom.comp_apply, h1]; rfl
  have hyx' : ∀ u, y.hom (x.hom u) = u := fun u => by rw [← AlgHom.comp_apply, h2]; rfl
  let φ : CPA P.Q k ≃ₐ[k] CPA P'.Q k := AlgEquiv.ofAlgHom x.hom y.hom h1 h2
  have hS2 : P.S ∈ (M 2 : Submodule k (CPA P.Q k)) := P.isPot.mem_M_two P.noLoops
  have hjac : ∀ v, v ∈ jac P'.S ↔ y.hom v ∈ jac P.S := by
    intro v
    rw [← jac_congr hc, mem_jac_iff_map φ (fun i => x.hom_ev i) P.S (y.hom v)]
    show v ∈ jac (x.hom P.S) ↔ x.hom (y.hom v) ∈ jac (x.hom P.S)
    rw [hxy']
  set U := (Dsp P.S).map (blkLin P.d i j g)
  let Λ : CPA P.Q k →ₗ[k] CPA P'.Q k := lenCompLin 1 ∘ₗ x.hom.toLinearMap
  let Λ' : CPA P'.Q k →ₗ[k] CPA P.Q k := lenCompLin 1 ∘ₗ y.hom.toLinearMap
  have hΛ : ∀ u, Λ u = lenComp 1 (x.hom u) := fun u => rfl
  have hΛ' : ∀ u, Λ' u = lenComp 1 (y.hom u) := fun u => rfl
  -- `U' = Λ U`
  have hU' : (Dsp P'.S).map (blkLin P'.d i j g) = U.map Λ := by
    ext w
    simp only [Submodule.mem_map, U]
    constructor
    · rintro ⟨u, ⟨v, hv, rfl⟩, rfl⟩
      have hv' : y.hom v ∈ jac P.S := (hjac v).mp hv
      have hvM : y.hom v ∈ (M 1 : Submodule k (CPA P.Q k)) := jac_le_M hS2 hv'
      refine ⟨blkLin P.d i j g (lenComp 1 (y.hom v)), ⟨lenComp 1 (y.hom v), ⟨y.hom v, hv', rfl⟩, rfl⟩, ?_⟩
      show lenComp 1 (x.hom (blkLin P.d i j g (lenComp 1 (y.hom v)))) = blkLin P'.d i j g (lenCompLin 1 v)
      rw [hom_blkLin hxg, lenComp_blkLin, ← lenComp_one_hom x hvM, hxy']; rfl
    · rintro ⟨u, ⟨u', ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
      have hvM : v ∈ (M 1 : Submodule k (CPA P.Q k)) := jac_le_M hS2 hv
      refine ⟨lenComp 1 (x.hom v), ⟨x.hom v, (hjac _).mpr (by rw [hyx']; exact hv), rfl⟩, ?_⟩
      show blkLin P'.d i j g (lenComp 1 (x.hom v)) = lenComp 1 (x.hom (blkLin P.d i j g (lenComp 1 v)))
      rw [hom_blkLin hxg, lenComp_blkLin, ← lenComp_one_hom x hvM]
  -- `Λ' Λ = id` on `U`
  have hU : (U.map Λ).map Λ' = U := by
    rw [← Submodule.map_comp]
    have key : ∀ v, (Λ' ∘ₗ Λ) (blkLin P.d i j g (lenCompLin 1 v)) = blkLin P.d i j g (lenComp 1 v) := by
      intro v
      have hB : blkLin P.d i j g (lenComp 1 v) ∈ (M 1 : Submodule k (CPA P.Q k)) := by
        rw [← lenComp_blkLin]; exact lenComp_mem 1
      show lenComp 1 (y.hom (lenComp 1 (x.hom (blkLin P.d i j g (lenComp 1 v))))) = _
      rw [← lenComp_one_hom y (x.hom_mem hB), hyx', ← lenComp_blkLin, lenComp_lenComp]
    ext w
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨u', ⟨v, hv, rfl⟩, rfl⟩ := hu
      rw [key]; exact ⟨lenComp 1 v, ⟨v, hv, rfl⟩, rfl⟩
    · intro hw
      refine ⟨w, hw, ?_⟩
      obtain ⟨u', ⟨v, _, rfl⟩, rfl⟩ := hw
      exact key v
  unfold tdim
  rw [hU']
  show Module.finrank k U = Module.finrank k (U.map Λ)
  apply le_antisymm
  · calc Module.finrank k U = Module.finrank k ((U.map Λ).map Λ') := by rw [hU]
      _ ≤ Module.finrank k (U.map Λ) := Submodule.finrank_map_le _ _
  · exact Submodule.finrank_map_le _ _

section SumComp

variable {Qc Q : Quiv V}

lemma inl_arr_mem_jac {T : CPA Qc k}
    (hT : Submodule.span k (Set.range fun c => cder c T) = Submodule.span k (Set.range (arr : Qc.Arr → CPA Qc k)))
    (S : CPA Q k) (c : Qc.Arr) :
    (arr (Sum.inl c) : CPA (Qc.sum Q) k) ∈ jac ((inlData Qc Q).hom T + (inrData Qc Q).hom S) := by
  have hmem : arr c ∈ Submodule.span k (Set.range fun c' => cder c' T) := by
    rw [hT]; exact Submodule.subset_span ⟨c, rfl⟩
  obtain ⟨coef, hcoef⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hmem
  have e : (arr (Sum.inl c) : CPA (Qc.sum Q) k) = (inlData Qc Q).hom (arr c) := by rw [hom_arr]; rfl
  rw [e, ← hcoef, map_sum]
  refine Finset.sum_induction _ (· ∈ jac _) (fun _ _ => (jac _).add_mem) (jac _).zero_mem fun c' _ => ?_
  rw [map_smul, ← cder_sum_inl c' T S]
  exact TwoSidedIdeal.smul_mem_aux _ _ (cder_mem_jac _ _)

lemma proj_mem_jac {T : CPA Qc k} (hT2 : T ∈ (M 2 : Submodule k (CPA Qc k))) (S : CPA Q k) {v : CPA (Qc.sum Q) k}
    (hv : v ∈ jac ((inlData Qc Q).hom T + (inrData Qc Q).hom S)) : (projData Qc Q).hom v ∈ jac S := by
  refine hom_mem_of_jac _ (isClosedSet_jac S) (fun a => ?_) hv
  cases a with
  | inl c => rw [cder_sum_inl, projData_inl (cder_mem_M_of (n := 1) hT2 c)]; exact (jac S).zero_mem
  | inr a => rw [cder_sum_inr, projData_inr]; exact cder_mem_jac S a

lemma coeff_proj_ofArr {z : CPA (Qc.sum Q) k} (hz : z ∈ (M 1 : Submodule k (CPA (Qc.sum Q) k))) (a : Q.Arr) :
    ((projData Qc Q).hom z).coeff (Path.ofArr a) = z.coeff (Path.ofArr (Sum.inr a : (Qc.sum Q).Arr)) := by
  have h1 : ((projData Qc Q).hom z).coeff (Path.ofArr a) =
      (lenComp 1 ((projData Qc Q).hom z)).coeff (Path.ofArr a) := by simp
  rw [h1, lenComp_one_hom _ hz, lenComp_one_eq_sum z, map_sum, sum_arr_sum]
  simp only [map_smul, hom_arr, coeff_lenComp, Path.len_ofArr, if_true, coeff_add, coeff_sum, coeff_smul]
  have h2 : ∀ c : Qc.Arr, (projData Qc Q (k := k)).x (Sum.inl c) = 0 := fun _ => rfl
  have h3 : ∀ a' : Q.Arr, (projData Qc Q (k := k)).x (Sum.inr a') = arr a' := fun _ => rfl
  simp only [h2, h3, coeff_zero, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add, coeff_arr_ofArr,
    mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- For `T` trivial and `S ∈ 𝔪³`, the degree-one part of `J(T + S)` is spanned by the arrows of `T`. -/
lemma Dsp_sum {T : CPA Qc k} (hT2 : T ∈ (M 2 : Submodule k (CPA Qc k)))
    (hT : Submodule.span k (Set.range fun c => cder c T) = Submodule.span k (Set.range (arr : Qc.Arr → CPA Qc k)))
    {S : CPA Q k} (hS3 : S ∈ (M 3 : Submodule k (CPA Q k))) :
    Dsp ((inlData Qc Q).hom T + (inrData Qc Q).hom S) =
      Submodule.span k (Set.range fun c => arr (k := k) (Q := Qc.sum Q) (Sum.inl c)) := by
  have hTS2 : (inlData Qc Q).hom T + (inrData Qc Q).hom S ∈ (M 2 : Submodule k (CPA (Qc.sum Q) k)) :=
    Submodule.add_mem _ ((inlData Qc Q).hom_mem hT2) ((inrData Qc Q).hom_mem (M_anti (by norm_num) hS3))
  apply le_antisymm
  · rintro w ⟨v, hv, rfl⟩
    have hvM : v ∈ (M 1 : Submodule k (CPA (Qc.sum Q) k)) := jac_le_M hTS2 hv
    have hp : (projData Qc Q).hom v ∈ (M 2 : Submodule k (CPA Q k)) := jac_le_M hS3 (proj_mem_jac hT2 S hv)
    have hinr : ∀ a : Q.Arr, v.coeff (Path.ofArr (Sum.inr a : (Qc.sum Q).Arr)) = 0 := fun a => by
      rw [← coeff_proj_ofArr hvM]; exact hp _ (by simp)
    show lenComp 1 v ∈ _
    rw [lenComp_one_eq_sum, sum_arr_sum]
    simp only [hinr, zero_smul, Finset.sum_const_zero, add_zero]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    refine ⟨arr (Sum.inl c), inl_arr_mem_jac hT S c, ?_⟩
    exact lenComp_one_arr _

end SumComp

/-- **The trivial arrow span of `Pt ⊕ Pr`** (DWZ (4.6)): for `Pt` trivial and `Pr` reduced, the block `i → j`,
degree `g` of the trivial arrow span of `Pt ⊕ Pr` has dimension the number of arrows `i → j` of degree `g` of
`Pt`. -/
theorem tdim_sum {Pt Pr : GQP V k G r} (hT : Pt.IsTrivial) (hR : Pr.IsReduced) (i j : V) (g : G) :
    tdim (Pt.sum Pr) i j g = (gArrows Pt.Q Pt.d i j).count g := by
  have hT2 : Pt.S ∈ (M 2 : Submodule k (CPA Pt.Q k)) := Pt.isPot.mem_M_two Pt.noLoops
  have hS3 : Pr.S ∈ (M 3 : Submodule k (CPA Pr.Q k)) := by
    intro q hq
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with h2 | h2
    · exact Pr.isPot.mem_M_two Pr.noLoops q h2
    · have := congrArg (fun F => CPA.coeff F q) hR
      simpa [h2] using this
  let B := {c : Pt.Q.Arr // Pt.Q.tl c = i ∧ Pt.Q.hd c = j ∧ Pt.d c = g}
  let f : B → CPA (Pt.Q.sum Pr.Q) k := fun c => arr (Sum.inl c.1)
  have hspan : (Dsp (Pt.sum Pr).S).map (blkLin (Pt.sum Pr).d i j g) = Submodule.span k (Set.range f) := by
    have e := Dsp_sum (Q := Pr.Q) hT2 hT.2 hS3
    show (Dsp ((inlData Pt.Q Pr.Q).hom Pt.S + (inrData Pt.Q Pr.Q).hom Pr.S)).map
      (blkLin (Sum.elim Pt.d Pr.d) i j g) = _
    rw [e, Submodule.map_span]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
      rw [blkLin_arr]
      split_ifs with h
      · exact Submodule.subset_span ⟨⟨c, h⟩, rfl⟩
      · exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨⟨c, hc⟩, rfl⟩
      refine Submodule.subset_span ⟨arr (Sum.inl c), ⟨c, rfl⟩, ?_⟩
      rw [blkLin_arr]
      split_ifs with h
      · rfl
      · exact absurd hc h
  have hli : LinearIndependent k f :=
    (linearIndependent_arr (Q := Pt.Q.sum Pr.Q)).comp (fun c : B => (Sum.inl c.1 : (Pt.Q.sum Pr.Q).Arr))
      (fun c c' h => Subtype.ext (Sum.inl_injective h))
  unfold tdim
  rw [hspan]
  refine (finrank_span_eq_card hli).trans ?_
  rw [count_gArrows, Fintype.card_subtype]
  congr 1
  ext c; simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]

/-- For a trivial graded QP `T`, `tdim T` counts all arrows of `T`. -/
theorem tdim_trivial {T : GQP V k G r} (hT : T.IsTrivial) (i j : V) (g : G) :
    tdim T i j g = (gArrows T.Q T.d i j).count g := by
  rw [tdim_eq_of_rightEquiv ((GRightEquiv.empty_sum T).trans (GRightEquiv.sum_comm _ T)),
    tdim_sum hT GQP.empty_isReduced]

end QuiverMutation.QP
