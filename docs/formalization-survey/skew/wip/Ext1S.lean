import QuiverMutation.Skew.ST.LESS

/-!
# Extensions, Happel–Ringel, Riedtmann–Schofield, [ST, L 4.1], Hom-Ext acyclicity

Milestone M3 (BLUEPRINT §5). Main results:
* `mono_or_epi` (**Happel–Ringel**, [HR82, L 4.1], [Hub, Cor 5]): `End X = End Y = k`,
  `Ext¹(Y, X) = 0` ⇒ every nonzero `X → Y` is vertexwise injective or vertexwise surjective;
* `univMapIn X Y : X^h → Y` and `univMapOut X Y : X → Y^h` (`h = dim Hom(X, Y)`), their universal
  properties (`homPostS_univMapIn_bijective`, `homPreS_univMapOut_bijective`), and
  `univMapIn_mono_or_epi`, `univMapOut_mono_or_epi` (**Riedtmann–Schofield**, [Hub, Prop 4, Cor 6]);
* `hom_eq_zero_or_ext_eq_zero` (**[ST, Lemma 4.1]** = [BRT2, Lemma 1.2], module form);
* `homExtArrow`, `homExt_acyclic` (**[ST, Prop 4.4]** = [BRT1, Thm 1.4]);
* extensions from cocycles (`cocycleSES η`, class `[η]`, `cocycleSES_split_iff`, pushout/pullback
  maps) and the **universal extensions** `univExtR X Y : 0 → Y → U → X^e → 0`,
  `univExtL X Y : 0 → Y^e → U → X → 0` (`e = dim Ext¹(X, Y)`) with connecting maps onto
  (bijective when `End = k`) and the resulting `homDimS_univExtR`, `extDimS_univExtR`, ….
* helpers (`descent.md` §5): `exists_ne_zero_of_homDim_ne_zero`, `dimv_le_of_injective`,
  `dimv_le_of_surjective`; also `HomSpS.eq_smul_id`, `SESS.euler_post`, `SESS.euler_pre`,
  `IsExcS.dimv_ne_zero`.

**Method.** Happel–Ringel and Riedtmann–Schofield are both instances of
`mono_or_epi_of_leftMin` / `mono_or_epi_of_rightMin`, a version of [Hub, Prop 4] that needs no
pushouts and no Krull–Schmidt: factor `u : X → T` as `X ↠ I ↪ T`, write the class `η` of
`0 → I → T → C → 0` as `π_* ξ` (right exactness), then `ξ = -φ_* η` (since `Ext¹(T, X) = 0`); with
`φπ = c · id` (`End X = k`), either `c ≠ 0` and `u` is mono, or `(πφ)² = 0` forces `η = 0` and
minimality of `u` forces `C = 0`. Acyclicity follows [BRT1, L 1.3] but replaces the minimal cycle
by an invariant on paths (`HomExt.NF`).
-/

namespace QuiverMutation.Skew

open QuiverMutation.ST (postcomp_injective postcomp_surjective precomp_injective precomp_surjective
  postcomp_exact precomp_exact exact_piMap finrank_coker_eq finrank_ker_eq_of_comm finrank_coker_eq_of_comm)

open Module

variable {n : ℕ} {k : Type} [Field k] {S : SpeciesS k n}

/-! ### Algebra of morphisms -/

section MorphismAlgebra

variable {W X Y Z : RepS S}

@[simp] lemma HomSpS.zero_apply (i : Fin n) (x : X.V i) : (0 : HomSpS X Y).1 i x = 0 := rfl

@[simp] lemma HomSpS.add_apply' (f g : HomSpS X Y) (i : Fin n) (x : X.V i) :
    (f + g).1 i x = f.1 i x + g.1 i x := rfl

@[simp] lemma HomSpS.sub_apply' (f g : HomSpS X Y) (i : Fin n) (x : X.V i) :
    (f - g).1 i x = f.1 i x - g.1 i x := rfl

@[simp] lemma HomSpS.neg_apply' (f : HomSpS X Y) (i : Fin n) (x : X.V i) :
    (-f).1 i x = -f.1 i x := rfl

@[simp] lemma HomSpS.smul_apply' (c : k) (f : HomSpS X Y) (i : Fin n) (x : X.V i) :
    (c • f).1 i x = c • f.1 i x := rfl

lemma HomSpS.sum_apply' {ι : Type*} (s : Finset ι) (f : ι → HomSpS X Y) (i : Fin n) (x : X.V i) :
    (∑ c ∈ s, f c).1 i x = ∑ c ∈ s, (f c).1 i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, HomSpS.add_apply', ih]

lemma HomSpS.ext' {f g : HomSpS X Y} (h : ∀ i x, f.1 i x = g.1 i x) : f = g :=
  Subtype.ext <| funext fun i => LinearMap.ext fun x => h i x

@[simp] lemma HomSpS.comp_zero (g : HomSpS Y Z) : HomSpS.comp g (0 : HomSpS X Y) = 0 :=
  HomSpS.ext' fun i x => by simp

@[simp] lemma HomSpS.zero_comp (f : HomSpS X Y) : HomSpS.comp (0 : HomSpS Y Z) f = 0 :=
  HomSpS.ext' fun i x => by simp

lemma HomSpS.comp_smul (g : HomSpS Y Z) (c : k) (f : HomSpS X Y) :
    HomSpS.comp g (c • f) = c • HomSpS.comp g f :=
  HomSpS.ext' fun i x => by simp

lemma HomSpS.smul_comp (c : k) (g : HomSpS Y Z) (f : HomSpS X Y) :
    HomSpS.comp (c • g) f = c • HomSpS.comp g f :=
  HomSpS.ext' fun i x => by simp

lemma HomSpS.comp_add (g : HomSpS Y Z) (f f' : HomSpS X Y) :
    HomSpS.comp g (f + f') = HomSpS.comp g f + HomSpS.comp g f' :=
  HomSpS.ext' fun i x => by simp

lemma HomSpS.add_comp (g g' : HomSpS Y Z) (f : HomSpS X Y) :
    HomSpS.comp (g + g') f = HomSpS.comp g f + HomSpS.comp g' f :=
  HomSpS.ext' fun i x => by simp

lemma HomSpS.comp_sub (g : HomSpS Y Z) (f f' : HomSpS X Y) :
    HomSpS.comp g (f - f') = HomSpS.comp g f - HomSpS.comp g f' :=
  HomSpS.ext' fun i x => by simp

lemma HomSpS.sub_comp (g g' : HomSpS Y Z) (f : HomSpS X Y) :
    HomSpS.comp (g - g') f = HomSpS.comp g f - HomSpS.comp g' f :=
  HomSpS.ext' fun i x => by simp

lemma HomSpS.comp_sum {ι : Type*} (s : Finset ι) (g : HomSpS Y Z) (f : ι → HomSpS X Y) :
    HomSpS.comp g (∑ c ∈ s, f c) = ∑ c ∈ s, HomSpS.comp g (f c) :=
  map_sum (HomSpS.compL X Y Z g) f s

lemma HomSpS.sum_comp {ι : Type*} (s : Finset ι) (g : ι → HomSpS Y Z) (f : HomSpS X Y) :
    HomSpS.comp (∑ c ∈ s, g c) f = ∑ c ∈ s, HomSpS.comp (g c) f :=
  map_sum ((HomSpS.compL X Y Z).flip f) g s

@[simp] lemma extPostS_zero (X : RepS S) : extPostS X (0 : HomSpS Y Z) = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [extPostS_mk, LinearMap.zero_apply, ← Submodule.Quotient.mk_zero]
  congr 1

@[simp] lemma extPreS_zero (Y : RepS S) : extPreS Y (0 : HomSpS W X) = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [extPreS_mk, LinearMap.zero_apply, ← Submodule.Quotient.mk_zero]
  congr 1
  funext p
  show h p ∘ₗ tens1 p ((0 : HomSpS W X).1 (S.src p)) = 0
  rw [show (0 : HomSpS W X).1 (S.src p) = 0 from rfl, tens1_zero, LinearMap.comp_zero]

end MorphismAlgebra

/-! ### Dimension helpers (M11 / `descent.md` §5 exports) -/

section DimHelpers

variable {X Y : RepS S}

/-- A nonzero `Hom` space has a nonzero morphism. -/
lemma exists_ne_zero_of_homDim_ne_zero (h : homDimS X Y ≠ 0) : ∃ f : HomSpS X Y, f ≠ 0 :=
  Module.finrank_pos_iff_exists_ne_zero.1 (Nat.pos_of_ne_zero h)

lemma homDimS_eq_zero_iff : homDimS X Y = 0 ↔ ∀ f : HomSpS X Y, f = 0 :=
  finrank_zero_iff_forall_zero

lemma extDimS_eq_zero_iff : extDimS X Y = 0 ↔ ∀ e : ExtSpS X Y, e = 0 :=
  finrank_zero_iff_forall_zero

/-- A vertexwise injective morphism `X → Y` has `dim X ≤ dim Y` coordinatewise. -/
lemma dimv_le_of_injective (f : HomSpS X Y) (hf : ∀ i, Function.Injective (f.1 i)) :
    X.dimv ≤ Y.dimv := by
  intro i
  simp only [RepS.dimv]
  exact_mod_cast LinearMap.finrank_le_finrank_of_injective (hf i)

/-- A vertexwise surjective morphism `X → Y` has `dim Y ≤ dim X` coordinatewise. -/
lemma dimv_le_of_surjective (f : HomSpS X Y) (hf : ∀ i, Function.Surjective (f.1 i)) :
    Y.dimv ≤ X.dimv := by
  intro i
  simp only [RepS.dimv]
  exact_mod_cast LinearMap.finrank_le_finrank_of_surjective (hf i)

/-- A nonzero representation has `id ≠ 0`. -/
lemma HomSpS.id_ne_zero (h : X.dimv ≠ 0) : HomSpS.id X ≠ 0 := by
  intro h0
  apply h
  funext i
  have hx : ∀ x : X.V i, x = 0 := fun x => by
    have := congrArg (fun f : HomSpS X X => f.1 i x) h0
    simpa using this
  simp only [RepS.dimv, Pi.zero_apply, Nat.cast_eq_zero]
  rw [Module.finrank_zero_iff]
  exact ⟨fun x y => by rw [hx x, hx y]⟩

end DimHelpers

/-! ### Mono or epi: the Riedtmann–Schofield argument

As in `ST/Ext1.lean`, with "`End X = k`" replaced by "`End X` is a division ring" (`EndDivS`): the endomorphism
`φ ∘ π` is either `0` or invertible. -/

section MonoOrEpi

/-- **Mono or epi, left version** (species). -/
theorem mono_or_epi_of_leftMinS {X T : RepS S} (hX : EndDivS X) (hTX : extDimS T X = 0)
    (u : HomSpS X T) (hmin : ∀ φ : HomSpS T T, HomSpS.comp φ u = 0 → φ = 0) :
    (∀ i, Function.Injective (u.1 i)) ∨ (∀ i, Function.Surjective (u.1 i)) := by
  obtain ⟨ξ, hξ⟩ := extPostS_surjective (cokerRepS u) (imProjS u) (imProjS_surjective u)
    (imSESRightS u).extClass
  have hξ0 : extPreS X (imSESRightS u).g ξ = 0 := extDimS_eq_zero_iff.1 hTX _
  obtain ⟨φ, hφ⟩ := ((imSESRightS u).exact_connPre_extPre X ξ).1 hξ0
  rw [(imSESRightS u).connPre_eq] at hφ
  by_cases hc : HomSpS.comp φ (imProjS u) = 0
  · set e := HomSpS.comp (imProjS u) φ with he
    have h1 : (imSESRightS u).extClass = -extPostS (cokerRepS u) e (imSESRightS u).extClass := by
      conv_lhs => rw [← hξ, ← hφ]
      rw [map_neg, he, extPostS_comp, LinearMap.comp_apply]
    have h2 : HomSpS.comp e e = 0 := by
      rw [he, HomSpS.comp_assoc, ← HomSpS.comp_assoc φ, hc, HomSpS.zero_comp, HomSpS.comp_zero]
    have hη : (imSESRightS u).extClass = 0 := by
      rw [h1]
      conv_lhs => rw [h1]
      rw [map_neg, neg_neg, ← LinearMap.comp_apply, ← extPostS_comp, h2, extPostS_zero,
        LinearMap.zero_apply]
    obtain ⟨σ, hσ⟩ := (imSESRightS u).extClass_eq_zero_iff.1 hη
    have hψ : HomSpS.comp σ (imSESRightS u).g = 0 := by
      refine hmin _ ?_
      rw [HomSpS.comp_assoc]
      change HomSpS.comp σ (HomSpS.comp (cokerProjS u) u) = 0
      rw [cokerProjS_comp, HomSpS.comp_zero]
    have hg : (imSESRightS u).g = 0 := by
      calc (imSESRightS u).g = HomSpS.comp (HomSpS.comp (imSESRightS u).g σ) (imSESRightS u).g := by
            rw [hσ]; rfl
        _ = HomSpS.comp (imSESRightS u).g (HomSpS.comp σ (imSESRightS u).g) := rfl
        _ = 0 := by rw [hψ, HomSpS.comp_zero]
    right
    intro i y
    have h3 : (imSESRightS u).g.1 i y = 0 := by rw [hg]; rfl
    change (Submodule.Quotient.mk y : T.V i ⧸ LinearMap.range (u.1 i)) = 0 at h3
    exact (Submodule.Quotient.mk_eq_zero _).1 h3
  · obtain ⟨g, hg, -⟩ := hX _ hc
    left
    intro i x x' hxx'
    have e : ∀ y, (HomSpS.comp g (HomSpS.comp φ (imProjS u))).1 i y = y := fun y => by rw [hg]; rfl
    have h1 : (HomSpS.comp φ (imProjS u)).1 i x = (HomSpS.comp φ (imProjS u)).1 i x' := by
      simp only [HomSpS.comp_apply, LinearMap.comp_apply]
      congr 1
      exact Subtype.ext hxx'
    rw [← e x, ← e x', HomSpS.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, h1]

/-- **Mono or epi, right version** (species). -/
theorem mono_or_epi_of_rightMinS {T Y : RepS S} (hY : EndDivS Y) (hYT : extDimS Y T = 0)
    (u : HomSpS T Y) (hmin : ∀ φ : HomSpS T T, HomSpS.comp u φ = 0 → φ = 0) :
    (∀ i, Function.Injective (u.1 i)) ∨ (∀ i, Function.Surjective (u.1 i)) := by
  obtain ⟨ξ, hξ⟩ := extPreS_surjective (kerRepS u) (imInclS u) (imInclS_injective u)
    (imSESLeftS u).extClass
  have hξ0 : extPostS Y (imSESLeftS u).f ξ = 0 := extDimS_eq_zero_iff.1 hYT _
  obtain ⟨φ, hφ⟩ := ((imSESLeftS u).exact_connPost_extPost Y ξ).1 hξ0
  rw [(imSESLeftS u).connPost_eq] at hφ
  by_cases hc : HomSpS.comp (imInclS u) φ = 0
  · set e := HomSpS.comp φ (imInclS u) with he
    have h1 : (imSESLeftS u).extClass = extPreS (kerRepS u) e (imSESLeftS u).extClass := by
      conv_lhs => rw [← hξ, ← hφ]
      rw [he, extPreS_comp, LinearMap.comp_apply]
    have h2 : HomSpS.comp e e = 0 := by
      rw [he, HomSpS.comp_assoc, ← HomSpS.comp_assoc (imInclS u), hc, HomSpS.zero_comp,
        HomSpS.comp_zero]
    have hε : (imSESLeftS u).extClass = 0 := by
      rw [h1]
      conv_lhs => rw [h1]
      rw [← LinearMap.comp_apply, ← extPreS_comp, h2, extPreS_zero, LinearMap.zero_apply]
    obtain ⟨σ, hσ⟩ := (imSESLeftS u).extClass_eq_zero_iff.1 hε
    have hψ : HomSpS.comp σ (imProjS u) - HomSpS.id T = 0 := by
      refine hmin _ ?_
      rw [HomSpS.comp_sub, HomSpS.comp_id]
      change HomSpS.comp (imInclS u) (HomSpS.comp (HomSpS.comp (imProjS u) σ) (imProjS u)) - u = 0
      have : HomSpS.comp (imProjS u) σ = HomSpS.id (imRepS u) := hσ
      rw [this, HomSpS.id_comp, imInclS_comp_imProjS, sub_self]
    left
    intro i x x' hxx'
    have h3 : (HomSpS.comp σ (imProjS u)).1 i x = (HomSpS.comp σ (imProjS u)).1 i x' := by
      simp only [HomSpS.comp_apply, LinearMap.comp_apply]
      congr 1
      exact Subtype.ext hxx'
    rw [sub_eq_zero.1 hψ] at h3
    exact h3
  · obtain ⟨g, -, hg⟩ := hY _ hc
    right
    intro i y
    have e : (HomSpS.comp (HomSpS.comp (imInclS u) φ) g).1 i y = y := by rw [hg]; rfl
    obtain ⟨x, hx⟩ := (φ.1 i (g.1 i y)).2
    exact ⟨x, hx.trans e⟩

/-- **Happel–Ringel** for species ([HR82, L 4.1]): `End X`, `End Y` division rings and `Ext¹(Y, X) = 0` ⇒ a
nonzero `f : X → Y` is vertexwise injective or vertexwise surjective. -/
theorem mono_or_epiS {X Y : RepS S} (hX : EndDivS X) (hY : EndDivS Y)
    (hYX : extDimS Y X = 0) (f : HomSpS X Y) (hf : f ≠ 0) :
    (∀ i, Function.Injective (f.1 i)) ∨ (∀ i, Function.Surjective (f.1 i)) := by
  refine mono_or_epi_of_leftMinS hX hYX f fun φ hφ => ?_
  by_contra hne
  obtain ⟨g, hg, -⟩ := hY φ hne
  apply hf
  calc f = HomSpS.comp (HomSpS.comp g φ) f := by rw [hg]; rfl
    _ = HomSpS.comp g (HomSpS.comp φ f) := rfl
    _ = 0 := by rw [hφ, HomSpS.comp_zero]

/-- [ST, Lemma 4.1] in the form actually proved: for exceptional `E`, `F` with `Ext¹(F, E) = 0`,
`Hom(E, F)` and `Ext¹(E, F)` are not both nonzero. -/
theorem hom_eq_zero_or_ext_eq_zero_of_ext {E F : RepS S} (hE : IsExcS E) (hF : IsExcS F)
    (hFE : extDimS F E = 0) : homDimS E F = 0 ∨ extDimS E F = 0 := by
  by_contra h
  rw [not_or] at h
  obtain ⟨f, hf⟩ := exists_ne_zero_of_homDim_ne_zero h.1
  rcases mono_or_epiS hE.2.1 hF.2.1 hFE f hf with hm | he
  · -- `Ext¹(F, F) ↠ Ext¹(E, F)`
    have := extDimS_le_of_injective F f hm
    rw [hF.2.2] at this
    exact h.2 (Nat.le_zero.1 this)
  · -- `Ext¹(E, E) ↠ Ext¹(E, F)`
    have := extDimS_le_of_surjective E f he
    rw [hE.2.2] at this
    exact h.2 (Nat.le_zero.1 this)

/-- **[ST, Lemma 4.1]** = [BRT2, Lemma 1.2] (module form): if `(E, F)` is an exceptional pair,
at most one of `Hom(E, F)`, `Ext¹(E, F)` is nonzero. -/
theorem hom_eq_zero_or_ext_eq_zero {E F : RepS S} (hE : IsExcS E) (hF : IsExcS F)
    (h : homDimS F E = 0 ∧ extDimS F E = 0) : homDimS E F = 0 ∨ extDimS E F = 0 :=
  hom_eq_zero_or_ext_eq_zero_of_ext hE hF h.2

end MonoOrEpi

/-! ### Powers: projections and inclusions -/

section Pow

variable (X : RepS S) (p : ℕ)

/-- The `c`-th projection `X^p → X`. -/
noncomputable def powProj (c : Fin p) : HomSpS (X.pow p) X :=
  ⟨fun _ => LinearMap.proj c, mem_HomSpS.2 fun q => LinearMap.ext fun t => by
    have h := piTens_tens1_apply q p (N := X.V (S.src q)) LinearMap.id c t
    rw [tens1_id, LinearMap.id_apply, LinearMap.comp_id] at h
    exact congrArg (X.arr q) h.symm⟩

/-- The `c`-th inclusion `X → X^p`. -/
noncomputable def powIncl (c : Fin p) : HomSpS X (X.pow p) :=
  ⟨fun i => LinearMap.single (S.F i) (fun _ : Fin p => X.V i) c,
    mem_HomSpS.2 fun q => LinearMap.ext fun t => by
      change LinearMap.piMap (fun _ => X.arr q) (piTens q p (X.V (S.src q))
        (tens1 q (LinearMap.single (S.F (S.src q)) (fun _ : Fin p => X.V (S.src q)) c) t)) =
          Pi.single c (X.arr q t)
      rw [piTens_tens1_single]
      funext c'
      rcases eq_or_ne c' c with rfl | h
      · simp
      · simp [Pi.single_eq_of_ne h]⟩

@[simp] lemma powProj_apply (c : Fin p) (i : Fin n) (v : (X.pow p).V i) :
    (powProj X p c).1 i v = v c := rfl

@[simp] lemma powIncl_apply (c : Fin p) (i : Fin n) (x : X.V i) :
    (powIncl X p c).1 i x = (Pi.single c x : Fin p → X.V i) := rfl

lemma powProj_comp_powIncl (c d : Fin p) :
    HomSpS.comp (powProj X p c) (powIncl X p d) = if c = d then HomSpS.id X else 0 := by
  refine HomSpS.ext' fun i x => ?_
  split_ifs with h
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- Morphisms out of `X^p` are determined by their restrictions to the summands. -/
lemma HomSpS.ext_powLeft {W : RepS S} {φ ψ : HomSpS (X.pow p) W}
    (h : ∀ d, HomSpS.comp φ (powIncl X p d) = HomSpS.comp ψ (powIncl X p d)) : φ = ψ := by
  refine Subtype.ext <| funext fun i => LinearMap.pi_ext fun d x => ?_
  exact LinearMap.congr_fun (congrFun (congrArg Subtype.val (h d)) i) x

/-- Morphisms into `X^p` are determined by their components. -/
lemma HomSpS.ext_powRight {W : RepS S} {φ ψ : HomSpS W (X.pow p)}
    (h : ∀ c, HomSpS.comp (powProj X p c) φ = HomSpS.comp (powProj X p c) ψ) : φ = ψ :=
  HomSpS.ext' fun i w => funext fun c =>
    LinearMap.congr_fun (congrFun (congrArg Subtype.val (h c)) i) w

end Pow

/-! ### Universal (evaluation) maps and Riedtmann–Schofield -/

section UnivMap

open Classical

variable (X Y : RepS S)

/-! For species, `Hom(X, Y)` is a right module over the division ring `End X`; the universal map uses an
`End X`-basis. We obtain one without building the division ring: an *independent* family `g : Fin q → Hom(X, Y)`
is one for which `a ↦ Σ_c g_c ∘ a_c`, `Hom(X, X^q) → Hom(X, Y)`, is injective; a family of maximal length (at most
`dim Hom(X, Y)`) is also spanning when `End X` is a division ring. -/

/-- The morphism `X^q → Y` with components `g c`. -/
noncomputable def ofFamIn {q : ℕ} (g : Fin q → HomSpS X Y) : HomSpS (X.pow q) Y :=
  ∑ c, HomSpS.comp (g c) (powProj X q c)

/-- The morphism `X → Y^q` with components `g c`. -/
noncomputable def ofFamOut {q : ℕ} (g : Fin q → HomSpS X Y) : HomSpS X (Y.pow q) :=
  ∑ c, HomSpS.comp (powIncl Y q c) (g c)

lemma ofFamIn_comp_powIncl {q : ℕ} (g : Fin q → HomSpS X Y) (d : Fin q) :
    HomSpS.comp (ofFamIn X Y g) (powIncl X q d) = g d := by
  rw [ofFamIn, HomSpS.sum_comp, Finset.sum_eq_single d]
  · rw [HomSpS.comp_assoc, powProj_comp_powIncl, if_pos rfl, HomSpS.comp_id]
  · intro c _ hc
    rw [HomSpS.comp_assoc, powProj_comp_powIncl, if_neg hc, HomSpS.comp_zero]
  · intro h; exact absurd (Finset.mem_univ d) h

lemma powProj_comp_ofFamOut {q : ℕ} (g : Fin q → HomSpS X Y) (c : Fin q) :
    HomSpS.comp (powProj Y q c) (ofFamOut X Y g) = g c := by
  rw [ofFamOut, HomSpS.comp_sum, Finset.sum_eq_single c]
  · rw [← HomSpS.comp_assoc, powProj_comp_powIncl, if_pos rfl, HomSpS.id_comp]
  · intro d _ hd
    rw [← HomSpS.comp_assoc, powProj_comp_powIncl, if_neg (Ne.symm hd), HomSpS.zero_comp]
  · intro h; exact absurd (Finset.mem_univ c) h

lemma homPostS_ofFamIn {q : ℕ} (g : Fin q → HomSpS X Y) (a : HomSpS X (X.pow q)) :
    homPostS X (ofFamIn X Y g) a = ∑ c, HomSpS.comp (g c) (HomSpS.comp (powProj X q c) a) := by
  rw [homPostS_apply, ofFamIn, HomSpS.sum_comp]
  rfl

lemma homPreS_ofFamOut {q : ℕ} (g : Fin q → HomSpS X Y) (b : HomSpS (Y.pow q) Y) :
    homPreS Y (ofFamOut X Y g) b = ∑ c, HomSpS.comp (HomSpS.comp b (powIncl Y q c)) (g c) := by
  rw [homPreS_apply, ofFamOut, HomSpS.comp_sum]
  rfl

/-- A morphism into `X^q` is the sum of its components. -/
lemma eq_sum_powIncl {W : RepS S} {q : ℕ} (a : HomSpS W (X.pow q)) :
    a = ∑ c, HomSpS.comp (powIncl X q c) (HomSpS.comp (powProj X q c) a) := by
  refine HomSpS.ext_powRight X q fun d => ?_
  rw [HomSpS.comp_sum, Finset.sum_eq_single d]
  · rw [← HomSpS.comp_assoc, powProj_comp_powIncl, if_pos rfl, HomSpS.id_comp]
  · intro c _ hc; rw [← HomSpS.comp_assoc, powProj_comp_powIncl, if_neg (Ne.symm hc), HomSpS.zero_comp]
  · intro h; exact absurd (Finset.mem_univ d) h

/-- A morphism out of `X^q` is the sum of its components. -/
lemma eq_sum_powProj {W : RepS S} {q : ℕ} (b : HomSpS (X.pow q) W) :
    b = ∑ c, HomSpS.comp (HomSpS.comp b (powIncl X q c)) (powProj X q c) := by
  refine HomSpS.ext_powLeft X q fun d => ?_
  rw [HomSpS.sum_comp, Finset.sum_eq_single d]
  · rw [HomSpS.comp_assoc, powProj_comp_powIncl, if_pos rfl, HomSpS.comp_id]
  · intro c _ hc; rw [HomSpS.comp_assoc, powProj_comp_powIncl, if_neg hc, HomSpS.comp_zero]
  · intro h; exact absurd (Finset.mem_univ d) h

/-- Independence (over `End X`) of a family of morphisms `X → Y`. -/
def IndepIn {q : ℕ} (g : Fin q → HomSpS X Y) : Prop := Function.Injective (homPostS X (ofFamIn X Y g))

/-- Independence (over `End Y`) of a family of morphisms `X → Y`. -/
def IndepOut {q : ℕ} (g : Fin q → HomSpS X Y) : Prop := Function.Injective (homPreS Y (ofFamOut X Y g))

lemma one_le_homDimS_self {Z : RepS S} (hZ : Z.dimv ≠ 0) : 1 ≤ homDimS Z Z := by
  rw [homDimS, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Module.finrank_pos_iff_exists_ne_zero]
  exact ⟨HomSpS.id Z, HomSpS.id_ne_zero hZ⟩

lemma indepIn_le (hX : X.dimv ≠ 0) {q : ℕ} {g : Fin q → HomSpS X Y} (hg : IndepIn X Y g) :
    q ≤ homDimS X Y := by
  have h := LinearMap.finrank_le_finrank_of_injective hg
  change homDimS X (X.pow q) ≤ homDimS X Y at h
  rw [homDimS_pow_right] at h
  nlinarith [one_le_homDimS_self hX]

lemma indepOut_le (hY : Y.dimv ≠ 0) {q : ℕ} {g : Fin q → HomSpS X Y} (hg : IndepOut X Y g) :
    q ≤ homDimS X Y := by
  have h := LinearMap.finrank_le_finrank_of_injective hg
  change homDimS (Y.pow q) Y ≤ homDimS X Y at h
  rw [homDimS_pow_left] at h
  nlinarith [one_le_homDimS_self hY]

instance subsingleton_hom_pow_zero_right (W Z : RepS S) : Subsingleton (HomSpS W (Z.pow 0)) :=
  ⟨fun a b => HomSpS.ext' fun i x => funext fun c => c.elim0⟩

instance subsingleton_hom_pow_zero_left (W Z : RepS S) : Subsingleton (HomSpS (Z.pow 0) W) :=
  ⟨fun a b => HomSpS.ext' fun i x => by
    have : x = 0 := funext fun c => c.elim0
    rw [this, map_zero, map_zero]⟩

/-- The maximal length of an independent family (the `End X`-rank of `Hom(X, Y)`). -/
noncomputable def mIn : ℕ := Nat.findGreatest (fun q => ∃ g : Fin q → HomSpS X Y, IndepIn X Y g) (homDimS X Y)

/-- The maximal length of an `End Y`-independent family. -/
noncomputable def mOut : ℕ :=
  Nat.findGreatest (fun q => ∃ g : Fin q → HomSpS X Y, IndepOut X Y g) (homDimS X Y)

lemma exists_indepIn : ∃ g : Fin (mIn X Y) → HomSpS X Y, IndepIn X Y g :=
  Nat.findGreatest_spec (P := fun q => ∃ g : Fin q → HomSpS X Y, IndepIn X Y g) (Nat.zero_le _)
    ⟨Fin.elim0, fun a b _ => Subsingleton.elim a b⟩

lemma exists_indepOut : ∃ g : Fin (mOut X Y) → HomSpS X Y, IndepOut X Y g :=
  Nat.findGreatest_spec (P := fun q => ∃ g : Fin q → HomSpS X Y, IndepOut X Y g) (Nat.zero_le _)
    ⟨Fin.elim0, fun a b _ => Subsingleton.elim a b⟩

/-- The universal map `X^m → Y` (`m = mIn X Y`, the right `add X`-approximation of `Y`). -/
noncomputable def univMapInS : HomSpS (X.pow (mIn X Y)) Y := ofFamIn X Y (exists_indepIn X Y).choose

/-- The universal map `X → Y^m` (`m = mOut X Y`, the left `add Y`-approximation of `X`). -/
noncomputable def univMapOutS : HomSpS X (Y.pow (mOut X Y)) := ofFamOut X Y (exists_indepOut X Y).choose

theorem homPostS_univMapInS_injective : Function.Injective (homPostS X (univMapInS X Y)) :=
  (exists_indepIn X Y).choose_spec

theorem homPreS_univMapOutS_injective : Function.Injective (homPreS Y (univMapOutS X Y)) :=
  (exists_indepOut X Y).choose_spec

/-- Universal property of `X^m → Y`: every `X → Y` factors through it (when `End X` is a division ring). -/
lemma surjective_of_indepIn (hX : EndDivS X) {m : ℕ} (g : Fin m → HomSpS X Y)
    (hg : IndepIn X Y g) (hmax : ∀ g' : Fin (m + 1) → HomSpS X Y, ¬ IndepIn X Y g') :
    Function.Surjective (homPostS X (ofFamIn X Y g)) := by
  intro f
  by_contra hf
  push_neg at hf
  let g' : Fin (m + 1) → HomSpS X Y := Fin.snoc g f
  have hind : IndepIn X Y g' := by
    rw [IndepIn, injective_iff_map_eq_zero]
    intro a ha
    rw [homPostS_ofFamIn, Fin.sum_univ_castSucc] at ha
    simp only [g', Fin.snoc_castSucc, Fin.snoc_last] at ha
    set a' : HomSpS X (X.pow m) :=
      ∑ c : Fin m, HomSpS.comp (powIncl X m c) (HomSpS.comp (powProj X (m + 1) c.castSucc) a) with ha'
    have hcomp : ∀ c : Fin m, HomSpS.comp (powProj X m c) a' =
        HomSpS.comp (powProj X (m + 1) c.castSucc) a := by
      intro c
      rw [ha', HomSpS.comp_sum, Finset.sum_eq_single c]
      · rw [← HomSpS.comp_assoc, powProj_comp_powIncl, if_pos rfl, HomSpS.id_comp]
      · intro d _ hd; rw [← HomSpS.comp_assoc, powProj_comp_powIncl, if_neg (Ne.symm hd), HomSpS.zero_comp]
      · intro h; exact absurd (Finset.mem_univ c) h
    have hpost : homPostS X (ofFamIn X Y g) a' =
        ∑ c : Fin m, HomSpS.comp (g c) (HomSpS.comp (powProj X (m + 1) c.castSucc) a) := by
      rw [homPostS_ofFamIn]
      exact Finset.sum_congr rfl fun c _ => by rw [hcomp c]
    set aL := HomSpS.comp (powProj X (m + 1) (Fin.last m)) a with haL
    by_cases hL : aL = 0
    · rw [hL, HomSpS.comp_zero, add_zero, ← hpost] at ha
      have h0 : a' = 0 := hg (by rw [ha, map_zero])
      refine HomSpS.ext_powRight X (m + 1) fun c => ?_
      rw [HomSpS.comp_zero]
      refine Fin.lastCases ?_ (fun c => ?_) c
      · exact hL
      · rw [← hcomp c, h0, HomSpS.comp_zero]
    · obtain ⟨b, -, hb⟩ := hX aL hL
      exfalso
      apply hf (-(HomSpS.comp a' b))
      rw [map_neg, homPostS_apply, ← HomSpS.comp_assoc]
      show -(HomSpS.comp (homPostS X (ofFamIn X Y g) a') b) = f
      rw [hpost, HomSpS.sum_comp]
      have hsum := congrArg (fun z => HomSpS.comp z b) ha
      simp only at hsum
      rw [HomSpS.add_comp, HomSpS.zero_comp, HomSpS.comp_assoc f aL b, hb, HomSpS.comp_id,
        HomSpS.sum_comp] at hsum
      rw [eq_neg_of_add_eq_zero_left hsum, neg_neg]
  exact hmax g' hind

theorem homPostS_univMapInS_surjective (hX0 : X.dimv ≠ 0) (hX : EndDivS X) :
    Function.Surjective (homPostS X (univMapInS X Y)) :=
  surjective_of_indepIn X Y hX _ (exists_indepIn X Y).choose_spec fun g' hg' =>
    Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (indepIn_le X Y hX0 hg') ⟨g', hg'⟩

/-- Universal property of `X → Y^m`: every `X → Y` factors through it (when `End Y` is a division ring). -/
lemma surjective_of_indepOut (hY : EndDivS Y) {m : ℕ} (g : Fin m → HomSpS X Y)
    (hg : IndepOut X Y g) (hmax : ∀ g' : Fin (m + 1) → HomSpS X Y, ¬ IndepOut X Y g') :
    Function.Surjective (homPreS Y (ofFamOut X Y g)) := by
  intro f
  by_contra hf
  push_neg at hf
  let g' : Fin (m + 1) → HomSpS X Y := Fin.snoc g f
  have hind : IndepOut X Y g' := by
    rw [IndepOut, injective_iff_map_eq_zero]
    intro b hb
    rw [homPreS_ofFamOut, Fin.sum_univ_castSucc] at hb
    simp only [g', Fin.snoc_castSucc, Fin.snoc_last] at hb
    set b' : HomSpS (Y.pow m) Y :=
      ∑ c : Fin m, HomSpS.comp (HomSpS.comp b (powIncl Y (m + 1) c.castSucc)) (powProj Y m c) with hb'
    have hcomp : ∀ c : Fin m, HomSpS.comp b' (powIncl Y m c) =
        HomSpS.comp b (powIncl Y (m + 1) c.castSucc) := by
      intro c
      rw [hb', HomSpS.sum_comp, Finset.sum_eq_single c]
      · rw [HomSpS.comp_assoc, powProj_comp_powIncl, if_pos rfl, HomSpS.comp_id]
      · intro d _ hd; rw [HomSpS.comp_assoc, powProj_comp_powIncl, if_neg hd, HomSpS.comp_zero]
      · intro h; exact absurd (Finset.mem_univ c) h
    have hpre : homPreS Y (ofFamOut X Y g) b' =
        ∑ c : Fin m, HomSpS.comp (HomSpS.comp b (powIncl Y (m + 1) c.castSucc)) (g c) := by
      rw [homPreS_ofFamOut]
      exact Finset.sum_congr rfl fun c _ => by rw [hcomp c]
    set bL := HomSpS.comp b (powIncl Y (m + 1) (Fin.last m)) with hbL
    by_cases hL : bL = 0
    · rw [hL, HomSpS.zero_comp, add_zero, ← hpre] at hb
      have h0 : b' = 0 := hg (by rw [hb, map_zero])
      refine HomSpS.ext_powLeft Y (m + 1) fun c => ?_
      rw [HomSpS.zero_comp]
      refine Fin.lastCases ?_ (fun c => ?_) c
      · exact hL
      · rw [← hcomp c, h0, HomSpS.zero_comp]
    · obtain ⟨e, he, -⟩ := hY bL hL
      exfalso
      apply hf (-(HomSpS.comp e b'))
      rw [map_neg, homPreS_apply, HomSpS.comp_assoc]
      show -(HomSpS.comp e (homPreS Y (ofFamOut X Y g) b')) = f
      rw [hpre, HomSpS.comp_sum]
      have hsum := congrArg (fun z => HomSpS.comp e z) hb
      simp only at hsum
      rw [HomSpS.comp_add, HomSpS.comp_zero, ← HomSpS.comp_assoc e bL f, he, HomSpS.id_comp,
        HomSpS.comp_sum] at hsum
      rw [eq_neg_of_add_eq_zero_left hsum, neg_neg]
  exact hmax g' hind

theorem homPreS_univMapOutS_surjective (hY0 : Y.dimv ≠ 0) (hY : EndDivS Y) :
    Function.Surjective (homPreS Y (univMapOutS X Y)) :=
  surjective_of_indepOut X Y hY _ (exists_indepOut X Y).choose_spec fun g' hg' =>
    Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (indepOut_le X Y hY0 hg') ⟨g', hg'⟩

theorem homPostS_univMapInS_bijective (hX0 : X.dimv ≠ 0) (hX : EndDivS X) :
    Function.Bijective (homPostS X (univMapInS X Y)) :=
  ⟨homPostS_univMapInS_injective X Y, homPostS_univMapInS_surjective X Y hX0 hX⟩

theorem homPreS_univMapOutS_bijective (hY0 : Y.dimv ≠ 0) (hY : EndDivS Y) :
    Function.Bijective (homPreS Y (univMapOutS X Y)) :=
  ⟨homPreS_univMapOutS_injective X Y, homPreS_univMapOutS_surjective X Y hY0 hY⟩

/-- `dim Hom(X, Y) = m · dim End X`. -/
theorem homDimS_eq_mIn (hX0 : X.dimv ≠ 0) (hX : EndDivS X) : homDimS X Y = mIn X Y * homDimS X X := by
  rw [← homDimS_pow_right]
  exact (LinearEquiv.ofBijective _ (homPostS_univMapInS_bijective X Y hX0 hX)).finrank_eq.symm

/-- `dim Hom(X, Y) = m · dim End Y`. -/
theorem homDimS_eq_mOut (hY0 : Y.dimv ≠ 0) (hY : EndDivS Y) : homDimS X Y = mOut X Y * homDimS Y Y := by
  rw [← homDimS_pow_left]
  exact (LinearEquiv.ofBijective _ (homPreS_univMapOutS_bijective X Y hY0 hY)).finrank_eq.symm

/-- `X^m → Y` is right minimal (weak form). -/
lemma univMapInS_rightMin (φ : HomSpS (X.pow (mIn X Y)) (X.pow (mIn X Y)))
    (hφ : HomSpS.comp (univMapInS X Y) φ = 0) : φ = 0 := by
  refine HomSpS.ext_powLeft X _ fun d => ?_
  rw [HomSpS.zero_comp]
  apply homPostS_univMapInS_injective X Y
  rw [map_zero, homPostS_apply, ← HomSpS.comp_assoc, hφ, HomSpS.zero_comp]

/-- `X → Y^m` is left minimal (weak form). -/
lemma univMapOutS_leftMin (φ : HomSpS (Y.pow (mOut X Y)) (Y.pow (mOut X Y)))
    (hφ : HomSpS.comp φ (univMapOutS X Y) = 0) : φ = 0 := by
  refine HomSpS.ext_powRight Y _ fun c => ?_
  rw [HomSpS.comp_zero]
  apply homPreS_univMapOutS_injective X Y
  rw [map_zero, homPreS_apply, HomSpS.comp_assoc, hφ, HomSpS.comp_zero]

variable {X Y}

/-- **Riedtmann–Schofield** for `X^m → Y` (species): `End Y` a division ring and `Ext¹(Y, X) = 0`. -/
theorem univMapInS_mono_or_epi_of (hY : EndDivS Y) (hYX : extDimS Y X = 0) :
    (∀ i, Function.Injective ((univMapInS X Y).1 i)) ∨
      (∀ i, Function.Surjective ((univMapInS X Y).1 i)) :=
  mono_or_epi_of_rightMinS hY (by rw [extDimS_pow_right, hYX, mul_zero]) _ (univMapInS_rightMin X Y)

/-- **Riedtmann–Schofield** for `X → Y^m` (species): `End X` a division ring and `Ext¹(Y, X) = 0`. -/
theorem univMapOutS_mono_or_epi_of (hX : EndDivS X) (hYX : extDimS Y X = 0) :
    (∀ i, Function.Injective ((univMapOutS X Y).1 i)) ∨
      (∀ i, Function.Surjective ((univMapOutS X Y).1 i)) :=
  mono_or_epi_of_leftMinS hX (by rw [extDimS_pow_left, hYX, mul_zero]) _ (univMapOutS_leftMin X Y)

/-- **Riedtmann–Schofield** (blueprint form) for an exceptional pair `(X, Y)`. -/
theorem univMapInS_mono_or_epi (hY : IsExcS Y) (hYX : homDimS Y X = 0 ∧ extDimS Y X = 0) :
    (∀ i, Function.Injective ((univMapInS X Y).1 i)) ∨
      (∀ i, Function.Surjective ((univMapInS X Y).1 i)) :=
  univMapInS_mono_or_epi_of hY.2.1 hYX.2

/-- **Riedtmann–Schofield** (blueprint form) for an exceptional pair `(X, Y)`. -/
theorem univMapOutS_mono_or_epi (hX : IsExcS X) (hYX : homDimS Y X = 0 ∧ extDimS Y X = 0) :
    (∀ i, Function.Injective ((univMapOutS X Y).1 i)) ∨
      (∀ i, Function.Surjective ((univMapOutS X Y).1 i)) :=
  univMapOutS_mono_or_epi_of hX.2.1 hYX.2

end UnivMap

/-! ### Dimension counts in exact sequences -/

section ExactDim

variable {T U V W Z : Type*} [AddCommGroup T] [Module k T] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]

/-- In an exact sequence `0 → U → V → W → Z` with `W → Z` injective, `U ≅ V`. -/
lemma finrank_eq_of_exact_inj {f : U →ₗ[k] V} {g : V →ₗ[k] W} {h : W →ₗ[k] Z}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hgh : Function.Exact g h)
    (hh : Function.Injective h) : finrank k V = finrank k U := by
  have hg : ∀ v, g v = 0 := fun v => hh (by rw [hgh.apply_apply_eq_zero, map_zero])
  have hs : Function.Surjective f := fun v => (hfg v).1 (hg v)
  exact (LinearEquiv.ofBijective f ⟨hf, hs⟩).finrank_eq.symm

/-- In an exact sequence `T → U → V → W → 0` with `T → U` surjective, `V ≅ W`. -/
lemma finrank_eq_of_exact_surj {e : T →ₗ[k] U} {f : U →ₗ[k] V} {g : V →ₗ[k] W}
    (he : Function.Surjective e) (hef : Function.Exact e f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) : finrank k V = finrank k W := by
  have hf : ∀ u, f u = 0 := fun u => by
    obtain ⟨t, rfl⟩ := he u
    exact hef.apply_apply_eq_zero t
  have hi : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    obtain ⟨u, rfl⟩ := (hfg v).1 hv
    rw [hf u]
    exact Submodule.zero_mem _
  exact (LinearEquiv.ofBijective g ⟨hi, hg⟩).finrank_eq

/-- In an exact sequence `T → U → V → W` with `T → U` surjective, `V ↪ W`. -/
lemma finrank_le_of_exact_surj [FiniteDimensional k W] {e : T →ₗ[k] U} {f : U →ₗ[k] V}
    {g : V →ₗ[k] W} (he : Function.Surjective e) (hef : Function.Exact e f)
    (hfg : Function.Exact f g) : finrank k V ≤ finrank k W := by
  have hi : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    obtain ⟨u, rfl⟩ := (hfg v).1 hv
    obtain ⟨t, rfl⟩ := he u
    rw [hef.apply_apply_eq_zero t]
    exact Submodule.zero_mem _
  exact LinearMap.finrank_le_finrank_of_injective hi

/-- In an exact sequence `U → V → W → Z` with `W → Z` injective, `U ↠ V`. -/
lemma finrank_le_of_exact_inj [FiniteDimensional k U] {f : U →ₗ[k] V} {g : V →ₗ[k] W}
    {h : W →ₗ[k] Z} (hfg : Function.Exact f g) (hgh : Function.Exact g h)
    (hh : Function.Injective h) : finrank k V ≤ finrank k U := by
  have hg : ∀ v, g v = 0 := fun v => hh (by rw [hgh.apply_apply_eq_zero, map_zero])
  exact LinearMap.finrank_le_finrank_of_surjective fun v => (hfg v).1 (hg v)

end ExactDim

/-! ### The Euler form is additive on short exact sequences -/

section EulerSES

variable {A B C : RepS S}

/-- `χ(M, B) = χ(M, A) + χ(M, C)` for `0 → A → B → C → 0`. -/
theorem SESS.euler_post (E : SESS A B C) (M : RepS S) :
    (homDimS M B : ℤ) - extDimS M B =
      ((homDimS M A : ℤ) - extDimS M A) + ((homDimS M C : ℤ) - extDimS M C) := by
  rw [euler_generalS, euler_generalS, euler_generalS, E.dimv_eq]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- `χ(B, M) = χ(A, M) + χ(C, M)` for `0 → A → B → C → 0`. -/
theorem SESS.euler_pre (E : SESS A B C) (M : RepS S) :
    (homDimS B M : ℤ) - extDimS B M =
      ((homDimS A M : ℤ) - extDimS A M) + ((homDimS C M : ℤ) - extDimS C M) := by
  rw [euler_generalS, euler_generalS, euler_generalS, E.dimv_eq]
  simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  ring

/-- Exceptional representations are nonzero: `dim X ≠ 0`. -/
theorem IsExcS.dimv_ne_zero {X : RepS S} (hX : IsExcS X) : X.dimv ≠ 0 := hX.1

end EulerSES

/-! ### Extensions from cocycles -/

section Cocycle

variable {X Y : RepS S}

/-- The extension of `X` by `Y` with cocycle `η ∈ C1S X Y`: `E_i = Y_i × X_i` and
`E_p = [[Y_p, η_p], [0, X_p]] ∘ (1 ⊗ -)`. -/
noncomputable def cocycleRep (η : C1S X Y) : RepS S where
  V i := Y.V i × X.V i
  arr p := LinearMap.prod
    (Y.arr p ∘ₗ tens1 p (LinearMap.fst (S.F (S.src p)) (Y.V (S.src p)) (X.V (S.src p))) +
      η p ∘ₗ tens1 p (LinearMap.snd (S.F (S.src p)) (Y.V (S.src p)) (X.V (S.src p))))
    (X.arr p ∘ₗ tens1 p (LinearMap.snd (S.F (S.src p)) (Y.V (S.src p)) (X.V (S.src p))))

@[simp] lemma cocycleRep_arr_fst (η : C1S X Y) (p : S.Arr) (v) :
    ((cocycleRep η).arr p v).1 = Y.arr p (tens1 p (LinearMap.fst _ _ _) v) +
      η p (tens1 p (LinearMap.snd _ _ _) v) := rfl

@[simp] lemma cocycleRep_arr_snd (η : C1S X Y) (p : S.Arr) (v) :
    ((cocycleRep η).arr p v).2 = X.arr p (tens1 p (LinearMap.snd _ _ _) v) := rfl

section ProdTens

open TensorProduct

variable (p : S.Arr) (M N : Type) [AddCommGroup M] [Module (S.F (S.src p)) M] [AddCommGroup N]
  [Module (S.F (S.src p)) N]

lemma tens1_fst_inl (t : S.E p ⊗[S.F (S.src p)] M) :
    tens1 p (LinearMap.fst (S.F (S.src p)) M N) (tens1 p (LinearMap.inl (S.F (S.src p)) M N) t) = t := by
  rw [← LinearMap.comp_apply (tens1 p _) (tens1 p _), ← tens1_comp, LinearMap.fst_comp_inl, tens1_id,
    LinearMap.id_apply]

lemma tens1_snd_inl (t : S.E p ⊗[S.F (S.src p)] M) :
    tens1 p (LinearMap.snd (S.F (S.src p)) M N) (tens1 p (LinearMap.inl (S.F (S.src p)) M N) t) = 0 := by
  rw [← LinearMap.comp_apply (tens1 p _) (tens1 p _), ← tens1_comp, LinearMap.snd_comp_inl, tens1_zero,
    LinearMap.zero_apply]

lemma tens1_fst_inr (t : S.E p ⊗[S.F (S.src p)] N) :
    tens1 p (LinearMap.fst (S.F (S.src p)) M N) (tens1 p (LinearMap.inr (S.F (S.src p)) M N) t) = 0 := by
  rw [← LinearMap.comp_apply (tens1 p _) (tens1 p _), ← tens1_comp, LinearMap.fst_comp_inr, tens1_zero,
    LinearMap.zero_apply]

lemma tens1_snd_inr (t : S.E p ⊗[S.F (S.src p)] N) :
    tens1 p (LinearMap.snd (S.F (S.src p)) M N) (tens1 p (LinearMap.inr (S.F (S.src p)) M N) t) = t := by
  rw [← LinearMap.comp_apply (tens1 p _) (tens1 p _), ← tens1_comp, LinearMap.snd_comp_inr, tens1_id,
    LinearMap.id_apply]

end ProdTens

/-- The inclusion `Y → E`, `y ↦ (y, 0)`. -/
noncomputable def cocycleInl (η : C1S X Y) : HomSpS Y (cocycleRep η) :=
  ⟨fun i => LinearMap.inl (S.F i) (Y.V i) (X.V i), mem_HomSpS.2 fun p => LinearMap.ext fun t => by
    have e1 := tens1_fst_inl p (Y.V (S.src p)) (X.V (S.src p)) t
    have e2 := tens1_snd_inl p (Y.V (S.src p)) (X.V (S.src p)) t
    refine Prod.ext ?_ ?_
    · exact (congrArg₂ (· + ·) (congrArg (Y.arr p) e1) (congrArg (η p) e2)).trans (by rw [map_zero, add_zero]; rfl)
    · exact (congrArg (X.arr p) e2).trans (map_zero _)⟩

/-- The projection `E → X`, `(y, x) ↦ x`. -/
noncomputable def cocycleSnd (η : C1S X Y) : HomSpS (cocycleRep η) X :=
  ⟨fun i => LinearMap.snd (S.F i) (Y.V i) (X.V i), mem_HomSpS.2 fun p => LinearMap.ext fun v => rfl⟩

/-- The short exact sequence `0 → Y → E → X → 0` of a cocycle. -/
noncomputable def cocycleSES (η : C1S X Y) : SESS Y (cocycleRep η) X where
  f := cocycleInl η
  g := cocycleSnd η
  inj _ := LinearMap.inl_injective
  surj _ := LinearMap.snd_surjective
  exact _ := Function.Exact.inl_snd

@[simp] lemma cocycleSES_f (η : C1S X Y) : (cocycleSES η).f = cocycleInl η := rfl
@[simp] lemma cocycleSES_g (η : C1S X Y) : (cocycleSES η).g = cocycleSnd η := rfl

/-- The class of the cocycle extension is `[η]` (section `x ↦ (0, x)`). -/
theorem cocycleSES_extClass (η : C1S X Y) :
    (cocycleSES η).extClass = Submodule.Quotient.mk η := by
  refine (cocycleSES η).extClass_eq (s := fun i => LinearMap.inr (S.F i) (Y.V i) (X.V i))
    (fun _ => rfl) ?_
  funext p
  refine LinearMap.ext fun x => ?_
  have e1 := tens1_fst_inr p (Y.V (S.src p)) (X.V (S.src p)) x
  have e2 := tens1_snd_inr p (Y.V (S.src p)) (X.V (S.src p)) x
  refine Prod.ext ?_ ?_
  · exact ((congrArg₂ (fun a b => a + b - 0) (congrArg (Y.arr p) e1) (congrArg (η p) e2)).trans
      (by rw [map_zero, zero_add, sub_zero])).symm
  · exact ((congrArg (fun a => X.arr p a - X.arr p x) e2).trans (sub_self _)).symm

/-- The cocycle extension splits iff the class of the cocycle is `0`. -/
theorem cocycleSES_split_iff (η : C1S X Y) :
    (∃ σ : HomSpS X (cocycleRep η), HomSpS.comp (cocycleSnd η) σ = HomSpS.id X) ↔
      (Submodule.Quotient.mk η : ExtSpS X Y) = 0 := by
  rw [← cocycleSES_extClass]
  exact (cocycleSES η).extClass_eq_zero_iff.symm

/-- Every class in `Ext¹(X, Y)` is the class of a short exact sequence `0 → Y → E → X → 0`. -/
theorem exists_ses_extClass (ξ : ExtSpS X Y) :
    ∃ η : C1S X Y, (cocycleSES η).extClass = ξ := by
  obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  exact ⟨η, cocycleSES_extClass η⟩

/-- **Pushout** of the cocycle extension of `η` along `φ : Y → Y'`: the morphism
`E(η) → E(φ ∘ η)`, `(y, x) ↦ (φ y, x)`. -/
def cocyclePushMap {Y' : RepS S} (φ : HomSpS Y Y') (η : C1S X Y) :
    HomSpS (cocycleRep η) (cocycleRep (postC1S X φ.1 η)) :=
  ⟨fun i => (φ.1 i).prodMap LinearMap.id, mem_HomSpS.2 fun i j a => LinearMap.ext fun v => by
    refine Prod.ext ?_ ?_
    · change Y'.arr i j a (φ.1 i v.1) + φ.1 j (η ⟨i, j, a⟩ v.2) =
        φ.1 j (Y.arr i j a v.1 + η ⟨i, j, a⟩ v.2)
      rw [map_add, HomSpS.comm]
    · change X.arr i j a v.2 + 0 = X.arr i j a v.2 + 0
      rfl⟩

/-- **Pullback** of the cocycle extension of `η` along `ψ : X' → X`: the morphism
`E(η ∘ ψ) → E(η)`, `(y, x') ↦ (y, ψ x')`. -/
def cocyclePullMap {X' : RepS S} (ψ : HomSpS X' X) (η : C1S X Y) :
    HomSpS (cocycleRep (preC1S Y ψ.1 η)) (cocycleRep η) :=
  ⟨fun i => LinearMap.id.prodMap (ψ.1 i), mem_HomSpS.2 fun i j a => LinearMap.ext fun v => by
    refine Prod.ext ?_ ?_
    · rfl
    · change X.arr i j a (ψ.1 i v.2) + 0 = ψ.1 j (X'.arr i j a v.2 + 0)
      rw [add_zero, add_zero, HomSpS.comm]⟩

lemma cocyclePushMap_comp_inl {Y' : RepS S} (φ : HomSpS Y Y') (η : C1S X Y) :
    HomSpS.comp (cocyclePushMap φ η) (cocycleInl η) =
      HomSpS.comp (cocycleInl (postC1S X φ.1 η)) φ :=
  HomSpS.ext' fun _ _ => rfl

lemma cocycleSnd_comp_pushMap {Y' : RepS S} (φ : HomSpS Y Y') (η : C1S X Y) :
    HomSpS.comp (cocycleSnd (postC1S X φ.1 η)) (cocyclePushMap φ η) = cocycleSnd η := rfl

lemma cocyclePullMap_comp_inl {X' : RepS S} (ψ : HomSpS X' X) (η : C1S X Y) :
    HomSpS.comp (cocyclePullMap ψ η) (cocycleInl (preC1S Y ψ.1 η)) = cocycleInl η :=
  HomSpS.ext' fun i _ => Prod.ext rfl (map_zero (ψ.1 i))

lemma cocycleSnd_comp_pullMap {X' : RepS S} (ψ : HomSpS X' X) (η : C1S X Y) :
    HomSpS.comp (cocycleSnd η) (cocyclePullMap ψ η) =
      HomSpS.comp ψ (cocycleSnd (preC1S Y ψ.1 η)) := rfl

/-- The class of the pushout extension is `φ_* [η]`. -/
lemma cocycleSES_extClass_push {Y' : RepS S} (φ : HomSpS Y Y') (η : C1S X Y) :
    (cocycleSES (postC1S X φ.1 η)).extClass = extPostS X φ (cocycleSES η).extClass := by
  rw [cocycleSES_extClass, cocycleSES_extClass, extPostS_mk]

/-- The class of the pullback extension is `ψ^* [η]`. -/
lemma cocycleSES_extClass_pull {X' : RepS S} (ψ : HomSpS X' X) (η : C1S X Y) :
    (cocycleSES (preC1S Y ψ.1 η)).extClass = extPreS Y ψ (cocycleSES η).extClass := by
  rw [cocycleSES_extClass, cocycleSES_extClass, extPreS_mk]

end Cocycle

/-! ### Universal extensions -/

section UnivExt

variable (X Y : RepS S)

/-- The basis of `Ext¹(X, Y)` used for the universal extensions. -/
noncomputable abbrev extBasis : Basis (Fin (extDimS X Y)) k (ExtSpS X Y) :=
  Module.finBasis k (ExtSpS X Y)

/-- Cocycles representing `extBasis X Y`. -/
noncomputable def extLift (c : Fin (extDimS X Y)) : C1S X Y :=
  (Submodule.Quotient.mk_surjective _ (extBasis X Y c)).choose

lemma mk_extLift (c : Fin (extDimS X Y)) :
    (Submodule.Quotient.mk (extLift X Y c) : ExtSpS X Y) = extBasis X Y c :=
  (Submodule.Quotient.mk_surjective _ (extBasis X Y c)).choose_spec

/-- The cocycle of `0 → Y → U → X^e → 0`: `θ_a (x_c)_c = Σ_c (η_c)_a x_c`. -/
noncomputable def univCocycleR : C1S (X.pow (extDimS X Y)) Y := fun p =>
  ∑ c, extLift X Y c p ∘ₗ (LinearMap.proj c : (Fin (extDimS X Y) → X.V p.1) →ₗ[k] X.V p.1)

/-- The cocycle of `0 → Y^e → U → X → 0`: `θ_a x = ((η_c)_a x)_c`. -/
noncomputable def univCocycleL : C1S X (Y.pow (extDimS X Y)) := fun p =>
  LinearMap.pi fun c => extLift X Y c p

/-- The middle term of the universal extension `0 → Y → U → X^e → 0`, `e = dim Ext¹(X, Y)`. -/
noncomputable abbrev univExtRObj : RepS S := cocycleRep (univCocycleR X Y)

/-- The **universal extension** `0 → Y → U → X^e → 0`, `e = dim Ext¹(X, Y)`: its connecting map
`Hom(X, X^e) → Ext¹(X, Y)` is onto (`connPostS_univExtR_surjective`), and an isomorphism if
`End X = k`. -/
noncomputable def univExtR : SESS Y (univExtRObj X Y) (X.pow (extDimS X Y)) :=
  cocycleSES (univCocycleR X Y)

/-- The middle term of the universal extension `0 → Y^e → U → X → 0`, `e = dim Ext¹(X, Y)`. -/
noncomputable abbrev univExtLObj : RepS S := cocycleRep (univCocycleL X Y)

/-- The **universal extension** `0 → Y^e → U → X → 0`, `e = dim Ext¹(X, Y)`: its connecting map
`Hom(Y^e, Y) → Ext¹(X, Y)` is onto (`connPreS_univExtL_surjective`), and an isomorphism if
`End Y = k`. -/
noncomputable def univExtL : SESS (Y.pow (extDimS X Y)) (univExtLObj X Y) X :=
  cocycleSES (univCocycleL X Y)

lemma connPostS_univExtR_powIncl (c : Fin (extDimS X Y)) :
    connPostS (univExtR X Y) X (powIncl X _ c) = extBasis X Y c := by
  rw [SESS.connPost_eq, univExtR, cocycleSES_extClass, extPreS_mk, ← mk_extLift]
  congr 1
  funext p
  refine LinearMap.ext fun x => ?_
  change (∑ c', extLift X Y c' p ∘ₗ (LinearMap.proj c' : (Fin (extDimS X Y) → X.V p.1) →ₗ[k] _))
    (Pi.single c x) = extLift X Y c p x
  rw [LinearMap.coe_sum, Finset.sum_apply, Finset.sum_eq_single c]
  · simp
  · intro c' _ hc'
    simp [Pi.single_eq_of_ne hc']
  · intro h; exact absurd (Finset.mem_univ c) h

lemma connPreS_univExtL_powProj (c : Fin (extDimS X Y)) :
    connPreS (univExtL X Y) Y (powProj Y _ c) = -extBasis X Y c := by
  rw [SESS.connPre_eq, univExtL, cocycleSES_extClass, extPostS_mk, ← mk_extLift]
  rfl

/-- The connecting map of the universal extension `0 → Y → U → X^e → 0` is onto. -/
theorem connPostS_univExtR_surjective : Function.Surjective (connPostS (univExtR X Y) X) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (extBasis X Y).span_eq, Submodule.span_le]
  rintro _ ⟨c, rfl⟩
  exact ⟨powIncl X _ c, connPostS_univExtR_powIncl X Y c⟩

/-- With `End X = k`, the connecting map `Hom(X, X^e) → Ext¹(X, Y)` is an isomorphism. -/
theorem connPostS_univExtR_bijective (hX : homDimS X X = 1) :
    Function.Bijective (connPostS (univExtR X Y) X) := by
  have hs := connPostS_univExtR_surjective X Y
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs, hs⟩
  change homDimS X (X.pow _) = extDimS X Y
  rw [homDimS_pow_right, hX, mul_one]

/-- The connecting map of the universal extension `0 → Y^e → U → X → 0` is onto. -/
theorem connPreS_univExtL_surjective : Function.Surjective (connPreS (univExtL X Y) Y) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (extBasis X Y).span_eq, Submodule.span_le]
  rintro _ ⟨c, rfl⟩
  exact ⟨-powProj Y _ c, by rw [map_neg, connPreS_univExtL_powProj, neg_neg]⟩

/-- With `End Y = k`, the connecting map `Hom(Y^e, Y) → Ext¹(X, Y)` is an isomorphism. -/
theorem connPreS_univExtL_bijective (hY : homDimS Y Y = 1) :
    Function.Bijective (connPreS (univExtL X Y) Y) := by
  have hs := connPreS_univExtL_surjective X Y
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs, hs⟩
  change homDimS (Y.pow _) Y = extDimS X Y
  rw [homDimS_pow_left, hY, mul_one]

/-- `Hom(X, U) ≅ Hom(X, Y)` for the universal extension `0 → Y → U → X^e → 0` (`End X = k`). -/
theorem homDimS_univExtR (hX : homDimS X X = 1) : homDimS X (univExtRObj X Y) = homDimS X Y :=
  finrank_eq_of_exact_inj ((univExtR X Y).homPost_injective X) ((univExtR X Y).exact_homPost X)
    ((univExtR X Y).exact_homPost_connPost X) (connPostS_univExtR_bijective X Y hX).1

/-- `Ext¹(X, U) ≅ Ext¹(X, X^e)` for the universal extension `0 → Y → U → X^e → 0`. -/
theorem extDimS_univExtR :
    extDimS X (univExtRObj X Y) = extDimS X Y * extDimS X X := by
  rw [← extDimS_pow_right]
  exact finrank_eq_of_exact_surj (connPostS_univExtR_surjective X Y)
    ((univExtR X Y).exact_connPost_extPost X) ((univExtR X Y).exact_extPost X)
    ((univExtR X Y).extPost_surjective X)

/-- `Hom(U, Y) ≅ Hom(X, Y)` for the universal extension `0 → Y^e → U → X → 0` (`End Y = k`). -/
theorem homDimS_univExtL (hY : homDimS Y Y = 1) : homDimS (univExtLObj X Y) Y = homDimS X Y :=
  finrank_eq_of_exact_inj ((univExtL X Y).homPre_injective Y) ((univExtL X Y).exact_homPre Y)
    ((univExtL X Y).exact_homPre_connPre Y) (connPreS_univExtL_bijective X Y hY).1

/-- `Ext¹(U, Y) ≅ Ext¹(Y^e, Y)` for the universal extension `0 → Y^e → U → X → 0`. -/
theorem extDimS_univExtL :
    extDimS (univExtLObj X Y) Y = extDimS X Y * extDimS Y Y := by
  rw [← extDimS_pow_left]
  exact finrank_eq_of_exact_surj (connPreS_univExtL_surjective X Y)
    ((univExtL X Y).exact_connPre_extPre Y) ((univExtL X Y).exact_extPre Y)
    ((univExtL X Y).extPre_surjective Y)

end UnivExt

/-! ### The Hom-Ext quiver of an exceptional sequence is acyclic

[ST, Prop 4.4] = [BRT1, Thm 1.4]. Arrows of the Hom-Ext quiver come in three kinds (Happel–Ringel):
*m-arrows* (a monomorphism `E a ↪ E b`, then `a < b`), *e-arrows* (an epimorphism `E a ↠ E b`,
then `a < b`) and *x-arrows* (`Ext¹(E b, E a) ≠ 0`, then `b < a`). [BRT1, L 1.3] gives the
composition rules `m m ⇒ m`, `e e ⇒ e`, `e x ⇒ x`, `x m ⇒ x` and "no `e m`". Instead of a minimal
cycle we use the invariant `NF` ("every path has a normal form `m`, `m? x⁺` or `m? x* e`"), which is
stable under appending an arrow, and check that no normal form is a cycle. -/

section HomExt

variable {m : ℕ}

/-- The arrows of the **Hom-Ext quiver** ([BRT1, §1.2]) of a family `E`: `a → b` if `a ≠ b` and
`Hom(E a, E b) ≠ 0` or `Ext¹(E b, E a) ≠ 0`. -/
def homExtArrow (E : Fin m → RepS S) (a b : Fin m) : Prop :=
  a ≠ b ∧ (homDimS (E a) (E b) ≠ 0 ∨ extDimS (E b) (E a) ≠ 0)

namespace HomExt

variable (E : Fin m → RepS S)

/-- An m-arrow: a monomorphism `E a ↪ E b`, with `a < b`. -/
def MArr (a b : Fin m) : Prop :=
  a < b ∧ ∃ f : HomSpS (E a) (E b), ∀ i, Function.Injective (f.1 i)

/-- An e-arrow: an epimorphism `E a ↠ E b`, with `a < b`. -/
def EArr (a b : Fin m) : Prop :=
  a < b ∧ ∃ f : HomSpS (E a) (E b), ∀ i, Function.Surjective (f.1 i)

/-- An x-arrow: `Ext¹(E b, E a) ≠ 0`, with `b < a`. -/
def XArr (a b : Fin m) : Prop :=
  b < a ∧ extDimS (E b) (E a) ≠ 0

/-- Normal forms of paths: `m`, `m? x⁺` or `m? x* e`. -/
def NF (a b : Fin m) : Prop :=
  MArr E a b ∨ (∃ p, Relation.ReflGen (MArr E) a p ∧ Relation.TransGen (XArr E) p b) ∨
    ∃ p q, Relation.ReflGen (MArr E) a p ∧ Relation.ReflTransGen (XArr E) p q ∧ EArr E q b

variable {E}

/-- [BRT1, L 1.3 (b)]. -/
lemma MArr.trans {a b c : Fin m} (h1 : MArr E a b) (h2 : MArr E b c) : MArr E a c := by
  obtain ⟨hab, f, hf⟩ := h1
  obtain ⟨hbc, g, hg⟩ := h2
  exact ⟨hab.trans hbc, HomSpS.comp g f, fun i => (hg i).comp (hf i)⟩

/-- [BRT1, L 1.3 (c)]. -/
lemma EArr.trans {a b c : Fin m} (h1 : EArr E a b) (h2 : EArr E b c) : EArr E a c := by
  obtain ⟨hab, f, hf⟩ := h1
  obtain ⟨hbc, g, hg⟩ := h2
  exact ⟨hab.trans hbc, HomSpS.comp g f, fun i => (hg i).comp (hf i)⟩

lemma XArr.transGen_lt {a b : Fin m} (h : Relation.TransGen (XArr E) a b) : b < a := by
  induction h with
  | single h => exact h.1
  | tail _ h ih => exact h.1.trans ih

variable (hE : (∀ a, IsExcS (E a)) ∧ ∀ a b, a < b → homDimS (E b) (E a) = 0 ∧ extDimS (E b) (E a) = 0)
include hE

lemma lt_of_extDim1_ne_zero {a c : Fin m} (h : extDimS (E c) (E a) ≠ 0) : c < a := by
  rcases lt_trichotomy c a with hca | rfl | hac
  · exact hca
  · exact absurd (hE.1 c).2 h
  · exact absurd (hE.2 a c hac).2 h

/-- Every arrow of the Hom-Ext quiver is an m-, e- or x-arrow (Happel–Ringel). -/
lemma arrow_cases {a b : Fin m} (h : homExtArrow E a b) :
    MArr E a b ∨ EArr E a b ∨ XArr E a b := by
  obtain ⟨hab, hh | hx⟩ := h
  · have hlt : a < b := by
      rcases lt_or_gt_of_ne hab with h1 | h1
      · exact h1
      · exact absurd (hE.2 b a h1).1 hh
    obtain ⟨f, hf⟩ := exists_ne_zero_of_homDim_ne_zero hh
    rcases mono_or_epiS (hE.1 a).2.1 (hE.1 b).2.1 (hE.2 a b hlt).2 f hf with h1 | h1
    · exact Or.inl ⟨hlt, f, h1⟩
    · exact Or.inr (Or.inl ⟨hlt, f, h1⟩)
  · exact Or.inr (Or.inr ⟨lt_of_extDim1_ne_zero hE hx, hx⟩)

/-- [BRT1, L 1.3 (d)]: `e x ⇒ x`. -/
lemma EArr.xArr {a b c : Fin m} (h1 : EArr E a b) (h2 : XArr E b c) : XArr E a c := by
  obtain ⟨_, f, hf⟩ := h1
  have hle := extDimS_le_of_surjective (E c) f hf
  have hne : extDimS (E c) (E a) ≠ 0 := fun h0 => h2.2 (Nat.le_zero.1 (h0 ▸ hle))
  exact ⟨lt_of_extDim1_ne_zero hE hne, hne⟩

/-- [BRT1, L 1.3 (e)]: `x m ⇒ x`. -/
lemma XArr.mArr {a b c : Fin m} (h1 : XArr E a b) (h2 : MArr E b c) : XArr E a c := by
  obtain ⟨_, f, hf⟩ := h2
  have hle := extDimS_le_of_injective (E a) f hf
  have hne : extDimS (E c) (E a) ≠ 0 := fun h0 => h1.2 (Nat.le_zero.1 (h0 ▸ hle))
  exact ⟨lt_of_extDim1_ne_zero hE hne, hne⟩

/-- [BRT1, L 1.3 (a)]: no e-arrow is followed by an m-arrow. (The composite `E a ↠ E b ↪ E c` is
nonzero, hence mono or epi by Happel–Ringel; then `E a → E b` or `E b → E c` is bijective, which
contradicts the Euler form: `χ(E b, E a) = 0 ≠ 1 = χ(E a, E a)`.) -/
lemma not_EArr_MArr {a b c : Fin m} (h1 : EArr E a b) (h2 : MArr E b c) : False := by
  obtain ⟨hab, p, hp⟩ := h1
  obtain ⟨hbc, q, hq⟩ := h2
  have hg : HomSpS.comp q p ≠ 0 := by
    intro h0
    apply HomSpS.id_ne_zero (hE.1 b).1
    refine HomSpS.ext' fun i y => ?_
    obtain ⟨x, rfl⟩ := hp i y
    apply hq i
    have := LinearMap.congr_fun (congrFun (congrArg Subtype.val h0) i) x
    change q.1 i (p.1 i x) = q.1 i 0
    rw [map_zero]
    exact this
  rcases mono_or_epiS (hE.1 a).2.1 (hE.1 c).2.1 (hE.2 a c (hab.trans hbc)).2 _ hg with h | h
  · have hpi : ∀ i, Function.Injective (p.1 i) := fun i =>
      Function.Injective.of_comp (f := ⇑(q.1 i)) (h i)
    have hd : (E a).dimv = (E b).dimv :=
      le_antisymm (dimv_le_of_injective p hpi) (dimv_le_of_surjective p hp)
    have h1 := euler_generalS (E b) (E a)
    have h2 := euler_generalS (E a) (E a)
    rw [hd] at h1 h2
    have h3 := h1.trans h2.symm
    rw [(hE.2 a b hab).1, (hE.2 a b hab).2, (hE.1 a).1, (hE.1 a).2] at h3
    norm_num at h3
  · have hqs : ∀ i, Function.Surjective (q.1 i) := fun i =>
      Function.Surjective.of_comp (g := ⇑(p.1 i)) (h i)
    have hd : (E b).dimv = (E c).dimv :=
      le_antisymm (dimv_le_of_injective q hq) (dimv_le_of_surjective q hqs)
    have h1 := euler_generalS (E c) (E b)
    have h2 := euler_generalS (E b) (E b)
    rw [hd] at h1 h2
    have h3 := h1.trans h2.symm
    rw [(hE.2 b c hbc).1, (hE.2 b c hbc).2, (hE.1 b).1, (hE.1 b).2] at h3
    norm_num at h3

lemma NF.single {a b : Fin m} (h : homExtArrow E a b) : NF E a b := by
  rcases arrow_cases hE h with hm | he | hx
  · exact Or.inl hm
  · exact Or.inr (Or.inr ⟨a, a, Relation.ReflGen.refl, Relation.ReflTransGen.refl, he⟩)
  · exact Or.inr (Or.inl ⟨a, Relation.ReflGen.refl, Relation.TransGen.single hx⟩)

lemma NF.tail {a b c : Fin m} (h : NF E a b) (hbc : homExtArrow E b c) : NF E a c := by
  rcases arrow_cases hE hbc with hm | he | hx
  · rcases h with h1 | ⟨p, hp, hx'⟩ | ⟨p, q, hp, hq, he'⟩
    · exact Or.inl (h1.trans hm)
    · obtain ⟨b', hpb', hb'b⟩ := Relation.TransGen.tail'_iff.1 hx'
      exact Or.inr (Or.inl ⟨p, hp, Relation.TransGen.tail' hpb' (hb'b.mArr hE hm)⟩)
    · exact (not_EArr_MArr hE he' hm).elim
  · rcases h with h1 | ⟨p, hp, hx'⟩ | ⟨p, q, hp, hq, he'⟩
    · exact Or.inr (Or.inr ⟨b, b, Relation.ReflGen.single h1, Relation.ReflTransGen.refl, he⟩)
    · exact Or.inr (Or.inr ⟨p, b, hp, hx'.to_reflTransGen, he⟩)
    · exact Or.inr (Or.inr ⟨p, q, hp, hq, he'.trans he⟩)
  · rcases h with h1 | ⟨p, hp, hx'⟩ | ⟨p, q, hp, hq, he'⟩
    · exact Or.inr (Or.inl ⟨b, Relation.ReflGen.single h1, Relation.TransGen.single hx⟩)
    · exact Or.inr (Or.inl ⟨p, hp, hx'.tail hx⟩)
    · exact Or.inr (Or.inl ⟨p, hp, Relation.TransGen.tail' hq (he'.xArr hE hx)⟩)

/-- No normal form is a cycle. -/
lemma NF.irrefl {a : Fin m} (h : NF E a a) : False := by
  rcases h with h1 | ⟨p, hp, hx'⟩ | ⟨p, q, hp, hq, he'⟩
  · exact lt_irrefl _ h1.1
  · rcases hp with _ | hm
    · exact lt_irrefl _ (XArr.transGen_lt hx')
    · obtain ⟨a', hpa', ha'a⟩ := Relation.TransGen.tail'_iff.1 hx'
      exact lt_irrefl _ (XArr.transGen_lt (Relation.TransGen.tail' hpa' (ha'a.mArr hE hm)))
  · rcases hp with _ | hm
    · rcases Relation.ReflTransGen.cases_head hq with rfl | ⟨a₁, ha₁, hq'⟩
      · exact lt_irrefl _ he'.1
      · exact lt_irrefl _ (XArr.transGen_lt (Relation.TransGen.tail' hq' (he'.xArr hE ha₁)))
    · exact not_EArr_MArr hE he' hm

end HomExt

/-- **[ST, Prop 4.4] = [BRT1, Thm 1.4]**: the Hom-Ext quiver of an exceptional sequence of modules
is acyclic. -/
theorem homExt_acyclic {E : Fin m → RepS S}
    (hE : (∀ a, IsExcS (E a)) ∧ ∀ a b, a < b → homDimS (E b) (E a) = 0 ∧ extDimS (E b) (E a) = 0) :
    ∀ a, ¬ Relation.TransGen (homExtArrow E) a a := by
  intro a h
  have key : ∀ b, Relation.TransGen (homExtArrow E) a b → HomExt.NF E a b := by
    intro b hb
    induction hb with
    | single h => exact HomExt.NF.single hE h
    | tail _ h ih => exact ih.tail hE h
  exact HomExt.NF.irrefl hE (key a h)


/-- `homExt_acyclic` for an exceptional sequence of shifted objects (shifts play no role). -/
theorem IsExcSeqS.homExt_acyclic {E : Fin m → SRepS S} (hE : IsExcSeqS E) :
    ∀ a, ¬ Relation.TransGen (homExtArrow fun b => (E b).X) a a :=
  _root_.QuiverMutation.ST.homExt_acyclic hE

end HomExt

end QuiverMutation.Skew
