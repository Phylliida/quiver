import QuiverMutation.WordProblem.AffineReach

/-!
# BOONEDEG, part A1: the presentation of `AffineReach` is the model group

`docs/formalization-survey/boonedeg/BLUEPRINT.md`, §2 (A) step 1. For every rule list and goal,
`IsTrivial (rels rules goal) w ↔ evalW (modelGens rules goal) w = 1` (`trivial_iff_model`): the forward map
`Pres → Model` (relators hold in the model; local copies of AffineReach's private lemmas) and the inverse map
`Model → Pres` (`towerLift`, `HNNExtension.lift`), which is a left inverse on generators.
-/

namespace BooneDeg

open WordProblem WordProblem.AffineReach

variable {d : ℕ} (rules : List (Rule d)) (goal : Vec d)

/-! ### Relators -/

theorem relTriv (r : Word (Gens d rules.length)) (hr : r ∈ rels rules goal) :
    evalW (fun i => (PresentedGroup.of i : Pres rules goal)) r = 1 := by
  rw [evalW_of]
  exact mk_relator_eq_one hr

theorem ruleRel_mem (j : Fin rules.length) {w : Word (Gens d rules.length)}
    (h : w ∈ (List.finRange (rules.get j).rank).map (relBasis rules j) ++
      [relLabel rules j, relCentral j]) : w ∈ rels rules goal := by
  unfold rels
  apply List.mem_append_left
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, by simp, h⟩)

theorem query_mem : queryWord rules.length goal ∈ rels rules goal := by
  simp [rels]

theorem presEvalTrans (p : Vec d) :
    evalW (fun i => (PresentedGroup.of i : Pres rules goal)) (transWord rules.length p) =
      presBase rules goal (trans p) :=
  evalW_transWord _ ((presBase rules goal).comp SemidirectProduct.inr) (presBase_trans_basis rules goal) p

theorem presEvalLabel (p : Vec d) :
    evalW (fun i => (PresentedGroup.of i : Pres rules goal)) (labelWord rules.length p) =
      presBase rules goal (label p) :=
  evalW_labelWord _ _ (presBase_label_zero rules goal) (presBase_trans_basis rules goal) p

/-- The rule relation for every element of the parameter base group. -/
theorem presRule (j : Fin rules.length) (g : Base (rules.get j).rank) :
    (PresentedGroup.of (gRule d j) : Pres rules goal) * presBase rules goal ((rules.get j).src.hom g) =
      presBase rules goal ((rules.get j).dst.hom g) * PresentedGroup.of (gRule d j) := by
  let r := rules.get j
  let s : Pres rules goal := PresentedGroup.of (gRule d j)
  have h : (MulAut.conj s).toMonoidHom.comp ((presBase rules goal).comp r.src.hom) =
      (presBase rules goal).comp r.dst.hom := by
    apply hom_ext
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        Embedding.hom_label, Embedding.point_zero, mul_inv_eq_iff_eq_mul]
      have hv := relTriv rules goal (relLabel rules j)
        (ruleRel_mem rules goal j (List.mem_append_right _ (by simp)))
      simpa only [relLabel, evalW_conj_iff, presEvalLabel] using hv
    · intro i
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Embedding.hom_trans,
        mul_inv_eq_iff_eq_mul]
      have hv := relTriv rules goal _ (ruleRel_mem rules goal j
        (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))
      simpa only [relBasis, evalW_conj_iff, presEvalTrans] using hv
  have hs := DFunLike.congr_fun h g
  simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    mul_inv_eq_iff_eq_mul] using hs

theorem presCentral (j : Fin rules.length) :
    (PresentedGroup.of (gGoal d rules.length) : Pres rules goal) * PresentedGroup.of (gRule d j) =
      PresentedGroup.of (gRule d j) * PresentedGroup.of (gGoal d rules.length) := by
  have hv := relTriv rules goal (relCentral j) (ruleRel_mem rules goal j (List.mem_append_right _ (by simp)))
  simpa only [relCentral, evalW_conj_iff, evalW_cons, evalW_nil, cond_true, mul_one] using hv

theorem presQuery :
    (PresentedGroup.of (gGoal d rules.length) : Pres rules goal) * presBase rules goal (label goal) =
      presBase rules goal (label goal) * PresentedGroup.of (gGoal d rules.length) := by
  have hv := relTriv rules goal _ (query_mem rules goal)
  simpa only [queryWord, evalW_conj_iff, presEvalLabel] using hv

/-! ### The forward map `Pres → Model` -/

theorem stepsTowerRel (j : Fin rules.length) (g : Base (rules.get j).rank) :
    (stepsTower rules).letter j * (stepsTower rules).emb ((rules.get j).src.hom g) =
      (stepsTower rules).emb ((rules.get j).dst.hom g) * (stepsTower rules).letter j := by
  let data := rules.map Rule.datum
  have hj : j.val < data.length := by simp [data]
  have hd : data[j.val] = (rules.get j).datum := by simp [data]
  have key : ∀ (a : HNNData (Base d)), data[j.val] = a → ∀ h : a.H,
      (stepsTower rules).letter j * (stepsTower rules).emb h =
        (stepsTower rules).emb (a.φ h) * (stepsTower rules).letter j := by
    rintro a rfl h
    exact tower_letter_rel data j hj h
  have hg := key _ hd ⟨(rules.get j).src.hom g, ⟨g, rfl⟩⟩
  rwa [Rule.datum_apply] at hg

theorem modelEvalTrans (p : Vec d) :
    evalW (modelGens rules goal) (transWord rules.length p) = modelBase rules goal (trans p) :=
  evalW_transWord _ ((modelBase rules goal).comp SemidirectProduct.inr)
    (by intro i; simp only [modelGens, genAssign_trans]; rfl) p

theorem modelEvalLabel (p : Vec d) :
    evalW (modelGens rules goal) (labelWord rules.length p) = modelBase rules goal (label p) :=
  evalW_labelWord _ _ (by simp [modelGens]) (by simp [modelGens]) p

theorem modelRule (j : Fin rules.length) (g : Base (rules.get j).rank) :
    (modelGens rules goal (gRule d j)) * modelBase rules goal ((rules.get j).src.hom g) =
      modelBase rules goal ((rules.get j).dst.hom g) * modelGens rules goal (gRule d j) := by
  simpa only [modelGens, genAssign_rule, modelBase, MonoidHom.comp_apply, map_mul] using
    congrArg (HNNExtension.of : (stepsTower rules).P →* Model rules goal) (stepsTowerRel rules j g)

theorem modelQuery (p : Vec d) :
    evalW (modelGens rules goal) (queryWord rules.length p) = 1 ↔
      (stepsTower rules).emb (label p) ∈ marked rules goal := by
  rw [queryWord, evalW_conj_iff, modelEvalLabel]
  simpa only [modelGens, genAssign_goal, modelBase, MonoidHom.comp_apply] using
    t_comm_iff (marked rules goal) ((stepsTower rules).emb (label p))

theorem modelRelators (w : Word (Gens d rules.length)) (hw : w ∈ rels rules goal) :
    evalW (modelGens rules goal) w = 1 := by
  unfold rels at hw
  rcases List.mem_append.mp hw with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨i, -, h⟩ := List.mem_flatMap.mp h
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp h
      have hcomm := (commute_trans (basis i) (basis j)).map (modelBase rules goal)
      simpa only [relTrans, evalW_conj_iff, evalW_cons, evalW_nil, cond_true, mul_one, modelGens,
        genAssign_trans] using hcomm.eq
    · obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp h
      rcases List.mem_append.mp hj with h | h
      · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
        simpa only [relBasis, evalW_conj_iff, modelEvalTrans, Embedding.hom_trans] using
          modelRule rules goal j (trans (basis i))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · simpa only [relLabel, evalW_conj_iff, modelEvalLabel, Embedding.hom_label,
            Embedding.point_zero] using modelRule rules goal j (label 0)
        · have hmem : (stepsTower rules).letter j ∈ marked rules goal :=
            Subgroup.subset_closure (Or.inr (Tower.letter_mem _ (by
              rw [stepsTower, tower_letters_length, List.length_map]; exact j.isLt)))
          simpa only [relCentral, evalW_conj_iff, evalW_cons, evalW_nil, cond_true, mul_one, modelGens,
            genAssign_goal, genAssign_rule] using (t_comm_iff (marked rules goal) _).2 hmem
  · rw [List.mem_singleton.mp h, modelQuery]
    exact Subgroup.subset_closure (Or.inl rfl)

/-! ### The inverse map `Model → Pres` -/

/-- Images of the letters. -/
noncomputable def ysP (i : ℕ) : Pres rules goal :=
  if h : i < rules.length then PresentedGroup.of (gRule d ⟨i, h⟩) else 1

theorem ysP_cond (i : ℕ) (hi : i < (rules.map Rule.datum).length) (h : ((rules.map Rule.datum)[i]).H) :
    ysP rules goal i * presBase rules goal h =
      presBase rules goal (((rules.map Rule.datum)[i]).φ h) * ysP rules goal i := by
  have hi' : i < rules.length := by simpa using hi
  have hd : (rules.map Rule.datum)[i] = (rules.get ⟨i, hi'⟩).datum := by simp
  have key : ∀ (a : HNNData (Base d)), a = (rules.get ⟨i, hi'⟩).datum → ∀ h : a.H,
      ysP rules goal i * presBase rules goal h = presBase rules goal (a.φ h) * ysP rules goal i := by
    rintro a rfl ⟨_, g, rfl⟩
    rw [Rule.datum_apply, ysP, dif_pos hi']
    exact presRule rules goal ⟨i, hi'⟩ g
  exact key _ hd h

/-- The tower part of the inverse map. -/
noncomputable def towerToPres : (stepsTower rules).P →* Pres rules goal :=
  towerLift (rules.map Rule.datum) (presBase rules goal) (ysP rules goal) (ysP_cond rules goal)

theorem towerToPres_emb (g : Base d) : towerToPres rules goal ((stepsTower rules).emb g) = presBase rules goal g :=
  towerLift_emb _ _ _ _ g

theorem towerToPres_letter (j : Fin rules.length) :
    towerToPres rules goal ((stepsTower rules).letter j) = PresentedGroup.of (gRule d j) := by
  have := towerLift_letter (rules.map Rule.datum) (presBase rules goal) (ysP rules goal)
    (ysP_cond rules goal) j (by simp)
  rw [ysP, dif_pos j.isLt] at this
  exact this

theorem marked_commute : ∀ a ∈ marked rules goal,
    (PresentedGroup.of (gGoal d rules.length) : Pres rules goal) * towerToPres rules goal a =
      towerToPres rules goal a * PresentedGroup.of (gGoal d rules.length) := by
  have hle : marked rules goal ≤ (Subgroup.centralizer
      {(PresentedGroup.of (gGoal d rules.length) : Pres rules goal)}).comap (towerToPres rules goal) := by
    rw [marked, Subgroup.closure_le]
    rintro x (hx | hx)
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      simp only [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff]
      rw [towerToPres_emb]
      exact (presQuery rules goal).symm
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      have hi' : i < rules.length := by
        rw [stepsTower, tower_letters_length, List.length_map] at hi; exact hi
      have hl : (stepsTower rules).letters[i] = (stepsTower rules).letter (⟨i, hi'⟩ : Fin rules.length) := by
        show _ = (stepsTower rules).letters.getD i 1
        rw [List.getD_eq_getElem _ _ hi]
      simp only [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff]
      rw [hl, towerToPres_letter]
      exact (presCentral rules goal ⟨i, hi'⟩).symm
  intro a ha
  have := hle ha
  simp only [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff] at this
  exact this.symm

/-- The inverse map `Model → Pres`. -/
noncomputable def modelToPres : Model rules goal →* Pres rules goal :=
  HNNExtension.lift (towerToPres rules goal) (PresentedGroup.of (gGoal d rules.length))
    (fun a => by simpa using marked_commute rules goal a a.2)

theorem gens_cases (i : Fin (Gens d rules.length)) :
    (∃ j : Fin d, i = gTrans j) ∨ i = gLabel d rules.length ∨ (∃ j : Fin rules.length, i = gRule d j) ∨
      i = gGoal d rules.length := by
  obtain ⟨v, hv⟩ := i
  by_cases h1 : v < d
  · exact Or.inl ⟨⟨v, h1⟩, Fin.ext (by simp [gTrans])⟩
  by_cases h2 : v = d
  · exact Or.inr (Or.inl (Fin.ext (by simp [gLabel, h2])))
  by_cases h3 : v < d + rules.length + 1
  · exact Or.inr (Or.inr (Or.inl ⟨⟨v - d - 1, by omega⟩, Fin.ext (by simp [gRule]; omega)⟩))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext (by simp [gGoal, Gens] at hv ⊢; omega))))

theorem modelToPres_gens (i : Fin (Gens d rules.length)) :
    modelToPres rules goal (modelGens rules goal i) = PresentedGroup.of i := by
  rcases gens_cases rules i with ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩ | rfl
  · simp only [modelGens, genAssign_trans, modelBase, MonoidHom.comp_apply, modelToPres,
      HNNExtension.lift_of]
    rw [towerToPres_emb, presBase_trans_basis]
  · simp only [modelGens, genAssign_label, modelBase, MonoidHom.comp_apply, modelToPres,
      HNNExtension.lift_of]
    rw [towerToPres_emb, presBase_label_zero]
  · simp only [modelGens, genAssign_rule, modelToPres, HNNExtension.lift_of]
    exact towerToPres_letter rules goal j
  · simp only [modelGens, genAssign_goal, modelToPres, HNNExtension.lift_t]

/-- **The word problem of the presentation is the word problem of the model.** -/
theorem trivial_iff_model (w : Word (Gens d rules.length)) :
    IsTrivial (rels rules goal) w ↔ evalW (modelGens rules goal) w = 1 := by
  constructor
  · intro hw
    let f : Pres rules goal →* Model rules goal := PresentedGroup.toGroup (f := modelGens rules goal) (by
      rintro _ ⟨w, hw, rfl⟩
      rw [lift_mk_eq_evalW]
      exact modelRelators rules goal w hw)
    have he := congrArg f ((isTrivial_iff_mk _ _).1 hw)
    rwa [toGroup_mk, map_one] at he
  · intro hw
    have he := congrArg (modelToPres rules goal) hw
    rw [map_one, ← evalW_hom] at he
    rw [isTrivial_iff_mk, ← evalW_of]
    rw [← he]
    congr 1
    funext i
    exact (modelToPres_gens rules goal i).symm

end BooneDeg
