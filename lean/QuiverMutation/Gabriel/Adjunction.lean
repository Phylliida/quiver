import QuiverMutation.Gabriel.ReflIndec

/-!
# `F_v^-` is left adjoint to `F_v^+` (GAB, part 1)

[BGP, §1, Lemma 1.2 / Thm 1.1]: for `IsSinkRefl v B R`, `W : Rep k R`, `V : Rep k B`, the maps
`φ ↦ F^+(φ) ∘ η_W` and `ψ ↦ ε_V ∘ F^-(ψ)` (unit `η = spsm`, counit `ε = smsp`) are inverse linear
isomorphisms `Hom(F^- W, V) ≃ Hom(W, F^+ V)` (`adjEquiv`), natural in `W` and `V` (`adjR_natural_left`,
`adjR_natural_right`).
-/

namespace QuiverMutation.Gabriel

open Module ST

variable {n : ℕ} {k : Type} [Field k]

variable {B R : Mat n} {v : Fin n} (hr : IsSinkRefl v B R)

/-- `φ ↦ F^+(φ) ∘ η`. -/
def adjR {W : Rep k R} {V : Rep k B} (φ : HomSp (Sm hr W) V) : HomSp W (Sp hr V) :=
  HomSp.comp (Sp.map hr φ) (spsm hr W)

/-- `ψ ↦ ε ∘ F^-(ψ)`. -/
def adjL {W : Rep k R} {V : Rep k B} (ψ : HomSp W (Sp hr V)) : HomSp (Sm hr W) V :=
  HomSp.comp (smsp hr V) (Sm.map hr ψ)

section

variable {W : Rep k R} {V : Rep k B}

lemma adjL_adjR (φ : HomSp (Sm hr W) V) : adjL hr (adjR hr φ) = φ := by
  refine HomSp.ext' fun j p => ?_
  obtain ⟨⟨w, y⟩, rfl⟩ := Submodule.mkQ_surjective _ p
  set ψ := HomSp.comp (Sp.map hr φ) (spsm hr W) with hψ
  change phi hr V j (ψ.1 j w, outSpMap ψ y) = φ.1 j (Submodule.Quotient.mk (w, y))
  by_cases hj : j = v
  · subst hj
    rw [phi_self]
    -- rewrite the class `[w, y] = [0, y]`
    have hwy : (Submodule.Quotient.mk (w, y) : (Sm hr W).V j) = Submodule.Quotient.mk (0, y) := by
      rw [Submodule.Quotient.eq, mem_smSub_self]; simp
    rw [hwy]
    have hrho : ∀ q : InArr B j, rho hr V (outSpMap ψ y) q =
        φ.1 q.1 (Submodule.Quotient.mk (y (arrEquiv hr q), 0)) := fun q => by
      change φ.1 q.1 (psi hr W q.1 (y (arrEquiv hr q))).1 = _
      rw [psi_ne hr W (InArr.ne hr q)]
    rw [hIn_apply]
    simp only [hrho, HomSp.comm φ]
    rw [← map_sum]
    congr 1
    have e1 : ∀ q : InArr B j, (Sm hr W).arr q.1 j q.2 (Submodule.Quotient.mk (y (arrEquiv hr q), 0)) =
        ((smSub j W j).mkQ ∘ₗ LinearMap.inr k _ _) (Pi.single (arrEquiv hr q) (y (arrEquiv hr q))) :=
      fun q => by
        change Submodule.Quotient.mk (smArr hr W q.1 j q.2 _) = _
        rw [smArr_ne_v hr W (InArr.ne hr q)]
        rfl
    simp only [e1]
    rw [← map_sum, Equiv.sum_comp (arrEquiv hr) (fun r => Pi.single r (y r)), Finset.univ_sum_single]
    rfl
  · rw [phi_ne hr V hj]
    change φ.1 j (psi hr W j w).1 = _
    rw [psi_ne hr W hj]
    congr 1
    rw [Submodule.Quotient.eq, mem_smSub_ne _ hj]; simp

lemma adjR_adjL (ψ : HomSp W (Sp hr V)) : adjR hr (adjL hr ψ) = ψ := by
  refine HomSp.ext' fun j w => ?_
  apply Subtype.ext
  set χ := adjL hr ψ with hχ
  change (χ.1 j (psi hr W j w).1, inSpMap χ (psi hr W j w).2) = (ψ.1 j w).1
  by_cases hj : j = v
  · subst hj
    rw [psi_self]
    have hmem := (mem_spSub_self V (ψ.1 j w).1).1 (ψ.1 j w).2
    refine Prod.ext ?_ ?_
    · simp only [map_zero]; exact hmem.1.symm
    · funext q
      change phi hr V q.1 (ψ.1 q.1 (W.arr j q.1 (arrEquiv hr q).2 w), outSpMap ψ 0) = _
      rw [phi_ne hr V (InArr.ne hr q)]
      simp only
      rw [← HomSp.comm ψ]
      change (spArr hr V j q.1 _ (ψ.1 j w).1).1 = _
      rw [spArr_v_ne hr V (InArr.ne hr q)]
      rfl
  · rw [psi_ne hr W hj]
    have hmem := (mem_spSub_ne V hj (ψ.1 j w).1).1 (ψ.1 j w).2
    refine Prod.ext ?_ ?_
    · change phi hr V j (ψ.1 j w, outSpMap ψ 0) = _
      rw [phi_ne hr V hj]
    · simp only [map_zero]; exact hmem.symm

/-- **The adjunction `F_v^- ⊣ F_v^+`** [BGP, §1]: `Hom(F^- W, V) ≃ Hom(W, F^+ V)`. -/
def adjEquiv : HomSp (Sm hr W) V ≃ₗ[k] HomSp W (Sp hr V) where
  toFun := adjR hr
  invFun := adjL hr
  map_add' φ φ' := HomSp.ext' fun j w => by
    apply Subtype.ext
    simp only [adjR, HomSp.comp_apply, LinearMap.comp_apply, Sp.map_apply, HomSp.add_apply']
    refine Prod.ext rfl ?_
    funext q; rfl
  map_smul' c φ := HomSp.ext' fun j w => by
    apply Subtype.ext
    simp only [adjR, HomSp.comp_apply, LinearMap.comp_apply, Sp.map_apply, HomSp.smul_apply',
      RingHom.id_apply]
    refine Prod.ext rfl ?_
    funext q; rfl
  left_inv := adjL_adjR hr
  right_inv := adjR_adjL hr

@[simp] lemma adjEquiv_apply (φ : HomSp (Sm hr W) V) : adjEquiv hr φ = adjR hr φ := rfl
@[simp] lemma adjEquiv_symm_apply (ψ : HomSp W (Sp hr V)) : (adjEquiv hr).symm ψ = adjL hr ψ := rfl

end

/-! ### Naturality -/

/-- Naturality of the unit. -/
lemma spsm_natural {W W' : Rep k R} (g : HomSp W W') :
    HomSp.comp (Sp.map hr (Sm.map hr g)) (spsm hr W) = HomSp.comp (spsm hr W') g := by
  refine HomSp.ext' fun j w => ?_
  apply Subtype.ext
  change ((Sm.map hr g).1 j (psi hr W j w).1, inSpMap (Sm.map hr g) (psi hr W j w).2) =
    psi hr W' j (g.1 j w)
  by_cases hj : j = v
  · subst hj
    rw [psi_self, psi_self]
    refine Prod.ext (map_zero _) ?_
    funext q
    change Submodule.Quotient.mk (g.1 q.1 (W.arr j q.1 (arrEquiv hr q).2 w), outSpMap g 0) =
      Submodule.Quotient.mk (W'.arr j q.1 (arrEquiv hr q).2 (g.1 j w), 0)
    rw [← HomSp.comm g, map_zero]
  · rw [psi_ne hr W hj, psi_ne hr W' hj]
    refine Prod.ext ?_ (map_zero _)
    change Submodule.Quotient.mk (g.1 j w, outSpMap g 0) = _
    rw [map_zero]

/-- **Naturality in `V`.** -/
lemma adjR_natural_right {W : Rep k R} {V V' : Rep k B} (f : HomSp V V') (φ : HomSp (Sm hr W) V) :
    adjR hr (HomSp.comp f φ) = HomSp.comp (Sp.map hr f) (adjR hr φ) := by
  simp only [adjR, Sp.map_comp, HomSp.comp_assoc]

/-- **Naturality in `W`.** -/
lemma adjR_natural_left {W W' : Rep k R} {V : Rep k B} (g : HomSp W W') (φ : HomSp (Sm hr W') V) :
    adjR hr (HomSp.comp φ (Sm.map hr g)) = HomSp.comp (adjR hr φ) g := by
  simp only [adjR, Sp.map_comp, HomSp.comp_assoc, spsm_natural]

end QuiverMutation.Gabriel

namespace QuiverMutation.Gabriel

open Module ST

variable {n : ℕ} {k : Type} [Field k]

variable {B R : Mat n} {v : Fin n} (hr : IsSinkRefl v B R)

/-! ### The simple at the reflected vertex is killed -/

lemma dimv_simpleRep_apply {B0 : Mat n} (v j : Fin n) :
    (simpleRep (k := k) (B0 := B0) v).dimv j = if j = v then 1 else 0 := by
  rw [dimv_simpleRep]; simp [simple, Pi.single_apply]

/-- **[BGP, §1]**: `F_v^+ S(v) = 0`. -/
theorem Sp_simple_isZero : (Sp hr (simpleRep (k := k) (B0 := B) v)).IsZero := by
  funext j
  by_cases hj : j = v
  · subst hj
    have h := dimv_Sp_self hr (simpleRep (k := k) (B0 := B) j)
    have hsum : ∑ i, ((B i j).toNat : ℤ) * (simpleRep (k := k) (B0 := B) j).dimv i = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [dimv_simpleRep_apply]
      by_cases hi : i = j
      · subst hi; rw [hr.sinkB i]; simp
      · simp [hi]
    rw [hsum] at h
    have h1 : 0 ≤ (Sp hr (simpleRep (k := k) (B0 := B) j)).dimv j := by simp [Rep.dimv]
    have h2 : (0 : ℤ) ≤ finrank k (LinearMap.range (hIn j (simpleRep (k := k) (B0 := B) j))) := by
      positivity
    simp only [Pi.zero_apply]
    omega
  · rw [dimv_Sp_ne hr _ hj, dimv_simpleRep_apply, if_neg hj]; rfl

/-- **[BGP, §1]**: `F_v^- S(v) = 0` (`v` a source of `R`). -/
theorem Sm_simple_isZero : (Sm hr (simpleRep (k := k) (B0 := R) v)).IsZero := by
  funext j
  by_cases hj : j = v
  · subst hj
    have h := dimv_Sm_self hr (simpleRep (k := k) (B0 := R) j)
    have hsum : ∑ i, ((R j i).toNat : ℤ) * (simpleRep (k := k) (B0 := R) j).dimv i = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [dimv_simpleRep_apply]
      by_cases hi : i = j
      · subst hi; rw [hr.srcR i]; simp
      · simp [hi]
    rw [hsum] at h
    have h1 : 0 ≤ (Sm hr (simpleRep (k := k) (B0 := R) j)).dimv j := by simp [Rep.dimv]
    have h2 : (0 : ℤ) ≤ finrank k (LinearMap.range (hOut j (simpleRep (k := k) (B0 := R) j))) := by
      positivity
    simp only [Pi.zero_apply]
    omega
  · rw [dimv_Sm_ne hr _ hj, dimv_simpleRep_apply, if_neg hj]; rfl

end QuiverMutation.Gabriel
