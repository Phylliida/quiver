import QuiverMutation.ST.LES

/-!
# Extensions, Happel–Ringel, Riedtmann–Schofield, [ST, L 4.1], Hom-Ext acyclicity

Milestone M3 (BLUEPRINT §5). Main results:
* `mono_or_epi` (**Happel–Ringel**, [HR82, L 4.1], [Hub, Cor 5]): `End X = End Y = k`,
  `Ext¹(Y, X) = 0` ⇒ every nonzero `X → Y` is vertexwise injective or vertexwise surjective;
* `univMapIn X Y : X^h → Y` and `univMapOut X Y : X → Y^h` (`h = dim Hom(X, Y)`), their universal
  properties (`homPost_univMapIn_bijective`, `homPre_univMapOut_bijective`), and
  `univMapIn_mono_or_epi`, `univMapOut_mono_or_epi` (**Riedtmann–Schofield**, [Hub, Prop 4, Cor 6]);
* `hom_eq_zero_or_ext_eq_zero` (**[ST, Lemma 4.1]** = [BRT2, Lemma 1.2], module form);
* `homExtArrow`, `homExt_acyclic` (**[ST, Prop 4.4]** = [BRT1, Thm 1.4]);
* extensions from cocycles (`cocycleSES η`, class `[η]`, `cocycleSES_split_iff`, pushout/pullback
  maps) and the **universal extensions** `univExtR X Y : 0 → Y → U → X^e → 0`,
  `univExtL X Y : 0 → Y^e → U → X → 0` (`e = dim Ext¹(X, Y)`) with connecting maps onto
  (bijective when `End = k`) and the resulting `homDim_univExtR`, `extDim1_univExtR`, ….
* helpers (`descent.md` §5): `exists_ne_zero_of_homDim_ne_zero`, `dimv_le_of_injective`,
  `dimv_le_of_surjective`; also `HomSp.eq_smul_id`, `SES.euler_post`, `SES.euler_pre`,
  `IsExc.dimv_ne_zero`.

**Method.** Happel–Ringel and Riedtmann–Schofield are both instances of
`mono_or_epi_of_leftMin` / `mono_or_epi_of_rightMin`, a version of [Hub, Prop 4] that needs no
pushouts and no Krull–Schmidt: factor `u : X → T` as `X ↠ I ↪ T`, write the class `η` of
`0 → I → T → C → 0` as `π_* ξ` (right exactness), then `ξ = -φ_* η` (since `Ext¹(T, X) = 0`); with
`φπ = c · id` (`End X = k`), either `c ≠ 0` and `u` is mono, or `(πφ)² = 0` forces `η = 0` and
minimality of `u` forces `C = 0`. Acyclicity follows [BRT1, L 1.3] but replaces the minimal cycle
by an invariant on paths (`HomExt.NF`).
-/

namespace QuiverMutation.ST

open Module

variable {n : ℕ} {k : Type} [Field k] {B0 : Mat n}

/-! ### Algebra of morphisms -/

section MorphismAlgebra

variable {W X Y Z : Rep k B0}

@[simp] lemma HomSp.zero_apply (i : Fin n) (x : X.V i) : (0 : HomSp X Y).1 i x = 0 := rfl

@[simp] lemma HomSp.add_apply' (f g : HomSp X Y) (i : Fin n) (x : X.V i) :
    (f + g).1 i x = f.1 i x + g.1 i x := rfl

@[simp] lemma HomSp.sub_apply' (f g : HomSp X Y) (i : Fin n) (x : X.V i) :
    (f - g).1 i x = f.1 i x - g.1 i x := rfl

@[simp] lemma HomSp.neg_apply' (f : HomSp X Y) (i : Fin n) (x : X.V i) :
    (-f).1 i x = -f.1 i x := rfl

@[simp] lemma HomSp.smul_apply' (c : k) (f : HomSp X Y) (i : Fin n) (x : X.V i) :
    (c • f).1 i x = c • f.1 i x := rfl

lemma HomSp.sum_apply' {ι : Type*} (s : Finset ι) (f : ι → HomSp X Y) (i : Fin n) (x : X.V i) :
    (∑ c ∈ s, f c).1 i x = ∑ c ∈ s, (f c).1 i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, HomSp.add_apply', ih]

lemma HomSp.ext' {f g : HomSp X Y} (h : ∀ i x, f.1 i x = g.1 i x) : f = g :=
  Subtype.ext <| funext fun i => LinearMap.ext fun x => h i x

@[simp] lemma HomSp.comp_zero (g : HomSp Y Z) : HomSp.comp g (0 : HomSp X Y) = 0 :=
  HomSp.ext' fun i x => by simp

@[simp] lemma HomSp.zero_comp (f : HomSp X Y) : HomSp.comp (0 : HomSp Y Z) f = 0 :=
  HomSp.ext' fun i x => by simp

lemma HomSp.comp_smul (g : HomSp Y Z) (c : k) (f : HomSp X Y) :
    HomSp.comp g (c • f) = c • HomSp.comp g f :=
  HomSp.ext' fun i x => by simp

lemma HomSp.smul_comp (c : k) (g : HomSp Y Z) (f : HomSp X Y) :
    HomSp.comp (c • g) f = c • HomSp.comp g f :=
  HomSp.ext' fun i x => by simp

lemma HomSp.comp_sub (g : HomSp Y Z) (f f' : HomSp X Y) :
    HomSp.comp g (f - f') = HomSp.comp g f - HomSp.comp g f' :=
  HomSp.ext' fun i x => by simp

lemma HomSp.sub_comp (g g' : HomSp Y Z) (f : HomSp X Y) :
    HomSp.comp (g - g') f = HomSp.comp g f - HomSp.comp g' f :=
  HomSp.ext' fun i x => by simp

lemma HomSp.comp_sum {ι : Type*} (s : Finset ι) (g : HomSp Y Z) (f : ι → HomSp X Y) :
    HomSp.comp g (∑ c ∈ s, f c) = ∑ c ∈ s, HomSp.comp g (f c) :=
  map_sum (HomSp.compL X Y Z g) f s

lemma HomSp.sum_comp {ι : Type*} (s : Finset ι) (g : ι → HomSp Y Z) (f : HomSp X Y) :
    HomSp.comp (∑ c ∈ s, g c) f = ∑ c ∈ s, HomSp.comp (g c) f :=
  map_sum ((HomSp.compL X Y Z).flip f) g s

@[simp] lemma extPost_zero (X : Rep k B0) : extPost X (0 : HomSp Y Z) = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [extPost_mk, LinearMap.zero_apply, ← Submodule.Quotient.mk_zero]
  congr 1

@[simp] lemma extPre_zero (Y : Rep k B0) : extPre Y (0 : HomSp W X) = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [extPre_mk, LinearMap.zero_apply, ← Submodule.Quotient.mk_zero]
  congr 1
  funext p
  refine LinearMap.ext fun v => ?_
  change h p 0 = 0
  exact map_zero _

end MorphismAlgebra

/-! ### Dimension helpers (M11 / `descent.md` §5 exports) -/

section DimHelpers

variable {X Y : Rep k B0}

/-- A nonzero `Hom` space has a nonzero morphism. -/
lemma exists_ne_zero_of_homDim_ne_zero (h : homDim X Y ≠ 0) : ∃ f : HomSp X Y, f ≠ 0 :=
  Module.finrank_pos_iff_exists_ne_zero.1 (Nat.pos_of_ne_zero h)

lemma homDim_eq_zero_iff : homDim X Y = 0 ↔ ∀ f : HomSp X Y, f = 0 :=
  finrank_zero_iff_forall_zero

lemma extDim1_eq_zero_iff : extDim1 X Y = 0 ↔ ∀ e : ExtSp X Y, e = 0 :=
  finrank_zero_iff_forall_zero

/-- A vertexwise injective morphism `X → Y` has `dim X ≤ dim Y` coordinatewise. -/
lemma dimv_le_of_injective (f : HomSp X Y) (hf : ∀ i, Function.Injective (f.1 i)) :
    X.dimv ≤ Y.dimv := by
  intro i
  simp only [Rep.dimv]
  exact_mod_cast LinearMap.finrank_le_finrank_of_injective (hf i)

/-- A vertexwise surjective morphism `X → Y` has `dim Y ≤ dim X` coordinatewise. -/
lemma dimv_le_of_surjective (f : HomSp X Y) (hf : ∀ i, Function.Surjective (f.1 i)) :
    Y.dimv ≤ X.dimv := by
  intro i
  simp only [Rep.dimv]
  exact_mod_cast LinearMap.finrank_le_finrank_of_surjective (hf i)

/-- If `End X = k` then `id_X ≠ 0`. -/
lemma HomSp.id_ne_zero (h : homDim X X = 1) : HomSp.id X ≠ 0 := by
  intro h0
  have h1 : ∀ f : HomSp X X, f = 0 := fun f => by
    rw [← HomSp.comp_id f, h0, HomSp.comp_zero]
  rw [homDim_eq_zero_iff.2 h1] at h
  exact zero_ne_one h

/-- If `End X = k`, every endomorphism is a scalar. -/
lemma HomSp.eq_smul_id (h : homDim X X = 1) (φ : HomSp X X) : ∃ c : k, φ = c • HomSp.id X := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ (HomSp.id_ne_zero h)).1 h φ
  exact ⟨c, hc.symm⟩

end DimHelpers

/-! ### Mono or epi: the Riedtmann–Schofield argument

[Hub, Prop 4] without pushouts or Krull–Schmidt. Let `u : X → T` with `End X = k` and
`Ext¹(T, X) = 0`, factored as `X ↠ I ↪ T`. If `u` is *left minimal* in the weak sense
`φ ∘ u = 0 → φ = 0` for `φ ∈ End T`, then `u` is mono or epi; dually for right minimal maps. -/

section MonoOrEpi

/-- **Mono or epi, left version.** `End X = k`, `Ext¹(T, X) = 0`, and `u : X → T` with
`φ ∘ u = 0 → φ = 0` for every `φ ∈ End T`. Then `u` is vertexwise injective or vertexwise
surjective. -/
theorem mono_or_epi_of_leftMin {X T : Rep k B0} (hX : homDim X X = 1) (hTX : extDim1 T X = 0)
    (u : HomSp X T) (hmin : ∀ φ : HomSp T T, HomSp.comp φ u = 0 → φ = 0) :
    (∀ i, Function.Injective (u.1 i)) ∨ (∀ i, Function.Surjective (u.1 i)) := by
  -- `η = [0 → im u → T → coker u → 0]`
  obtain ⟨ξ, hξ⟩ := extPost_surjective (cokerRep u) (imProj u) (imProj_surjective u)
    (imSESRight u).extClass
  have hξ0 : extPre X (imSESRight u).g ξ = 0 := extDim1_eq_zero_iff.1 hTX _
  obtain ⟨φ, hφ⟩ := ((imSESRight u).exact_connPre_extPre X ξ).1 hξ0
  rw [(imSESRight u).connPre_eq] at hφ
  obtain ⟨c, hc⟩ := HomSp.eq_smul_id hX (HomSp.comp φ (imProj u))
  by_cases hc0 : c = 0
  · subst hc0
    rw [zero_smul] at hc
    set e := HomSp.comp (imProj u) φ with he
    have h1 : (imSESRight u).extClass = -extPost (cokerRep u) e (imSESRight u).extClass := by
      conv_lhs => rw [← hξ, ← hφ]
      rw [map_neg, he, extPost_comp, LinearMap.comp_apply]
    have h2 : HomSp.comp e e = 0 := by
      rw [he, HomSp.comp_assoc, ← HomSp.comp_assoc φ, hc, HomSp.zero_comp, HomSp.comp_zero]
    have hη : (imSESRight u).extClass = 0 := by
      rw [h1]
      conv_lhs => rw [h1]
      rw [map_neg, neg_neg, ← LinearMap.comp_apply, ← extPost_comp, h2, extPost_zero,
        LinearMap.zero_apply]
    obtain ⟨σ, hσ⟩ := (imSESRight u).extClass_eq_zero_iff.1 hη
    have hψ : HomSp.comp σ (imSESRight u).g = 0 := by
      refine hmin _ ?_
      rw [HomSp.comp_assoc]
      change HomSp.comp σ (HomSp.comp (cokerProj u) u) = 0
      rw [cokerProj_comp, HomSp.comp_zero]
    have hg : (imSESRight u).g = 0 := by
      calc (imSESRight u).g = HomSp.comp (HomSp.comp (imSESRight u).g σ) (imSESRight u).g := by
            rw [hσ]; rfl
        _ = HomSp.comp (imSESRight u).g (HomSp.comp σ (imSESRight u).g) := rfl
        _ = 0 := by rw [hψ, HomSp.comp_zero]
    right
    intro i y
    have h3 : (imSESRight u).g.1 i y = 0 := by rw [hg]; rfl
    change (Submodule.Quotient.mk y : T.V i ⧸ LinearMap.range (u.1 i)) = 0 at h3
    exact (Submodule.Quotient.mk_eq_zero _).1 h3
  · left
    intro i x x' hxx'
    have h1 : (HomSp.comp φ (imProj u)).1 i x = (HomSp.comp φ (imProj u)).1 i x' := by
      simp only [HomSp.comp_apply, LinearMap.comp_apply]
      congr 1
      exact Subtype.ext hxx'
    rw [hc] at h1
    simp only [HomSp.smul_apply', HomSp.id_apply, LinearMap.id_apply] at h1
    exact smul_right_injective _ hc0 h1

/-- **Mono or epi, right version.** `End Y = k`, `Ext¹(Y, T) = 0`, and `u : T → Y` with
`u ∘ φ = 0 → φ = 0` for every `φ ∈ End T`. Then `u` is vertexwise injective or vertexwise
surjective. -/
theorem mono_or_epi_of_rightMin {T Y : Rep k B0} (hY : homDim Y Y = 1) (hYT : extDim1 Y T = 0)
    (u : HomSp T Y) (hmin : ∀ φ : HomSp T T, HomSp.comp u φ = 0 → φ = 0) :
    (∀ i, Function.Injective (u.1 i)) ∨ (∀ i, Function.Surjective (u.1 i)) := by
  -- `ε = [0 → ker u → T → im u → 0]`
  obtain ⟨ξ, hξ⟩ := extPre_surjective (kerRep u) (imIncl u) (imIncl_injective u)
    (imSESLeft u).extClass
  have hξ0 : extPost Y (imSESLeft u).f ξ = 0 := extDim1_eq_zero_iff.1 hYT _
  obtain ⟨φ, hφ⟩ := ((imSESLeft u).exact_connPost_extPost Y ξ).1 hξ0
  rw [(imSESLeft u).connPost_eq] at hφ
  obtain ⟨c, hc⟩ := HomSp.eq_smul_id hY (HomSp.comp (imIncl u) φ)
  by_cases hc0 : c = 0
  · subst hc0
    rw [zero_smul] at hc
    set e := HomSp.comp φ (imIncl u) with he
    have h1 : (imSESLeft u).extClass = extPre (kerRep u) e (imSESLeft u).extClass := by
      conv_lhs => rw [← hξ, ← hφ]
      rw [he, extPre_comp, LinearMap.comp_apply]
    have h2 : HomSp.comp e e = 0 := by
      rw [he, HomSp.comp_assoc, ← HomSp.comp_assoc (imIncl u), hc, HomSp.zero_comp,
        HomSp.comp_zero]
    have hε : (imSESLeft u).extClass = 0 := by
      rw [h1]
      conv_lhs => rw [h1]
      rw [← LinearMap.comp_apply, ← extPre_comp, h2, extPre_zero, LinearMap.zero_apply]
    obtain ⟨σ, hσ⟩ := (imSESLeft u).extClass_eq_zero_iff.1 hε
    have hψ : HomSp.comp σ (imProj u) - HomSp.id T = 0 := by
      refine hmin _ ?_
      rw [HomSp.comp_sub, HomSp.comp_id]
      change HomSp.comp (imIncl u) (HomSp.comp (HomSp.comp (imProj u) σ) (imProj u)) - u = 0
      have : HomSp.comp (imProj u) σ = HomSp.id (imRep u) := hσ
      rw [this, HomSp.id_comp, imIncl_comp_imProj, sub_self]
    left
    intro i x x' hxx'
    have h3 : (HomSp.comp σ (imProj u)).1 i x = (HomSp.comp σ (imProj u)).1 i x' := by
      simp only [HomSp.comp_apply, LinearMap.comp_apply]
      congr 1
      exact Subtype.ext hxx'
    rw [sub_eq_zero.1 hψ] at h3
    exact h3
  · right
    intro i y
    have h1 : (HomSp.comp (imIncl u) φ).1 i (c⁻¹ • y) = c • c⁻¹ • y := by
      rw [hc]; rfl
    rw [smul_smul, mul_inv_cancel₀ hc0, one_smul] at h1
    obtain ⟨x, hx⟩ := (φ.1 i (c⁻¹ • y)).2
    exact ⟨x, hx.trans h1⟩

/-- **Happel–Ringel** ([HR82, L 4.1]; [Hub, Cor 5]); needs only `End = k` on both sides: a
nonzero `f : X → Y` with `Ext¹(Y, X) = 0` is vertexwise injective or vertexwise surjective. -/
theorem mono_or_epi {X Y : Rep k B0} (hX : homDim X X = 1) (hY : homDim Y Y = 1)
    (hYX : extDim1 Y X = 0) (f : HomSp X Y) (hf : f ≠ 0) :
    (∀ i, Function.Injective ((f : (i : Fin n) → X.V i →ₗ[k] Y.V i) i)) ∨
      (∀ i, Function.Surjective ((f : (i : Fin n) → X.V i →ₗ[k] Y.V i) i)) := by
  refine mono_or_epi_of_leftMin hX hYX f fun φ hφ => ?_
  obtain ⟨c, rfl⟩ := HomSp.eq_smul_id hY φ
  rw [HomSp.smul_comp, HomSp.id_comp] at hφ
  rcases smul_eq_zero.1 hφ with h | h
  · rw [h, zero_smul]
  · exact absurd h hf

/-- [ST, Lemma 4.1] in the form actually proved: for exceptional `E`, `F` with `Ext¹(F, E) = 0`,
`Hom(E, F)` and `Ext¹(E, F)` are not both nonzero. -/
theorem hom_eq_zero_or_ext_eq_zero_of_ext {E F : Rep k B0} (hE : IsExc E) (hF : IsExc F)
    (hFE : extDim1 F E = 0) : homDim E F = 0 ∨ extDim1 E F = 0 := by
  by_contra h
  rw [not_or] at h
  obtain ⟨f, hf⟩ := exists_ne_zero_of_homDim_ne_zero h.1
  rcases mono_or_epi hE.1 hF.1 hFE f hf with hm | he
  · -- `Ext¹(F, F) ↠ Ext¹(E, F)`
    have := extDim1_le_of_injective F f hm
    rw [hF.2] at this
    exact h.2 (Nat.le_zero.1 this)
  · -- `Ext¹(E, E) ↠ Ext¹(E, F)`
    have := extDim1_le_of_surjective E f he
    rw [hE.2] at this
    exact h.2 (Nat.le_zero.1 this)

/-- **[ST, Lemma 4.1]** = [BRT2, Lemma 1.2] (module form): if `(E, F)` is an exceptional pair,
at most one of `Hom(E, F)`, `Ext¹(E, F)` is nonzero. -/
theorem hom_eq_zero_or_ext_eq_zero {E F : Rep k B0} (hE : IsExc E) (hF : IsExc F)
    (h : homDim F E = 0 ∧ extDim1 F E = 0) : homDim E F = 0 ∨ extDim1 E F = 0 :=
  hom_eq_zero_or_ext_eq_zero_of_ext hE hF h.2

end MonoOrEpi

/-! ### Powers: projections and inclusions -/

section Pow

variable (X : Rep k B0) (p : ℕ)

/-- The `c`-th projection `X^p → X`. -/
def powProj (c : Fin p) : HomSp (X.pow p) X :=
  ⟨fun _ => LinearMap.proj c, mem_HomSp.2 fun _ _ _ => LinearMap.ext fun _ => rfl⟩

/-- The `c`-th inclusion `X → X^p`. -/
def powIncl (c : Fin p) : HomSp X (X.pow p) :=
  ⟨fun i => LinearMap.single k (fun _ : Fin p => X.V i) c,
    mem_HomSp.2 fun i j a => LinearMap.ext fun x => Rep.pow_arr_single X p i j a c x⟩

@[simp] lemma powProj_apply (c : Fin p) (i : Fin n) (v : (X.pow p).V i) :
    (powProj X p c).1 i v = v c := rfl

@[simp] lemma powIncl_apply (c : Fin p) (i : Fin n) (x : X.V i) :
    (powIncl X p c).1 i x = (Pi.single c x : Fin p → X.V i) := rfl

lemma powProj_comp_powIncl (c d : Fin p) :
    HomSp.comp (powProj X p c) (powIncl X p d) = if c = d then HomSp.id X else 0 := by
  refine HomSp.ext' fun i x => ?_
  split_ifs with h
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- Morphisms out of `X^p` are determined by their restrictions to the summands. -/
lemma HomSp.ext_powLeft {W : Rep k B0} {φ ψ : HomSp (X.pow p) W}
    (h : ∀ d, HomSp.comp φ (powIncl X p d) = HomSp.comp ψ (powIncl X p d)) : φ = ψ := by
  refine Subtype.ext <| funext fun i => LinearMap.pi_ext fun d x => ?_
  exact LinearMap.congr_fun (congrFun (congrArg Subtype.val (h d)) i) x

/-- Morphisms into `X^p` are determined by their components. -/
lemma HomSp.ext_powRight {W : Rep k B0} {φ ψ : HomSp W (X.pow p)}
    (h : ∀ c, HomSp.comp (powProj X p c) φ = HomSp.comp (powProj X p c) ψ) : φ = ψ :=
  HomSp.ext' fun i w => funext fun c =>
    LinearMap.congr_fun (congrFun (congrArg Subtype.val (h c)) i) w

end Pow

/-! ### Universal (evaluation) maps and Riedtmann–Schofield -/

section UnivMap

variable (X Y : Rep k B0)

/-- The basis of `Hom(X, Y)` used to build the universal maps. -/
noncomputable abbrev homBasis : Basis (Fin (homDim X Y)) k (HomSp X Y) :=
  Module.finBasis k (HomSp X Y)

/-- The universal map `X^h → Y`, `h = dim Hom(X, Y)`: `(x_c)_c ↦ Σ_c b_c x_c`
(the right `add X`-approximation of `Y`). -/
noncomputable def univMapIn : HomSp (X.pow (homDim X Y)) Y :=
  ∑ c, HomSp.comp (homBasis X Y c) (powProj X _ c)

/-- The universal map `X → Y^h`, `h = dim Hom(X, Y)`: `x ↦ (b_c x)_c`
(the left `add Y`-approximation of `X`). -/
noncomputable def univMapOut : HomSp X (Y.pow (homDim X Y)) :=
  ∑ c, HomSp.comp (powIncl Y _ c) (homBasis X Y c)

lemma univMapIn_comp_powIncl (d : Fin (homDim X Y)) :
    HomSp.comp (univMapIn X Y) (powIncl X _ d) = homBasis X Y d := by
  rw [univMapIn, HomSp.sum_comp, Finset.sum_eq_single d]
  · rw [HomSp.comp_assoc, powProj_comp_powIncl, if_pos rfl, HomSp.comp_id]
  · intro c _ hc
    rw [HomSp.comp_assoc, powProj_comp_powIncl, if_neg hc, HomSp.comp_zero]
  · intro h; exact absurd (Finset.mem_univ d) h

lemma powProj_comp_univMapOut (c : Fin (homDim X Y)) :
    HomSp.comp (powProj Y _ c) (univMapOut X Y) = homBasis X Y c := by
  rw [univMapOut, HomSp.comp_sum, Finset.sum_eq_single c]
  · rw [← HomSp.comp_assoc, powProj_comp_powIncl, if_pos rfl, HomSp.id_comp]
  · intro d _ hd
    rw [← HomSp.comp_assoc, powProj_comp_powIncl, if_neg (Ne.symm hd), HomSp.zero_comp]
  · intro h; exact absurd (Finset.mem_univ c) h

/-- Universal property of `X^h → Y`: every `X → Y` factors through it. -/
theorem homPost_univMapIn_surjective : Function.Surjective (homPost X (univMapIn X Y)) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (homBasis X Y).span_eq, Submodule.span_le]
  rintro _ ⟨d, rfl⟩
  exact ⟨powIncl X _ d, univMapIn_comp_powIncl X Y d⟩

/-- With `End X = k`, postcomposition `Hom(X, X^h) → Hom(X, Y)` with the universal map is an
isomorphism. -/
theorem homPost_univMapIn_bijective (hX : homDim X X = 1) :
    Function.Bijective (homPost X (univMapIn X Y)) := by
  have hs := homPost_univMapIn_surjective X Y
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs, hs⟩
  change homDim X (X.pow _) = homDim X Y
  rw [homDim_pow_right, hX, mul_one]

/-- Universal property of `X → Y^h`: every `X → Y` factors through it. -/
theorem homPre_univMapOut_surjective : Function.Surjective (homPre Y (univMapOut X Y)) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (homBasis X Y).span_eq, Submodule.span_le]
  rintro _ ⟨c, rfl⟩
  exact ⟨powProj Y _ c, powProj_comp_univMapOut X Y c⟩

/-- With `End Y = k`, precomposition `Hom(Y^h, Y) → Hom(X, Y)` with the universal map is an
isomorphism. -/
theorem homPre_univMapOut_bijective (hY : homDim Y Y = 1) :
    Function.Bijective (homPre Y (univMapOut X Y)) := by
  have hs := homPre_univMapOut_surjective X Y
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs, hs⟩
  change homDim (Y.pow _) Y = homDim X Y
  rw [homDim_pow_left, hY, mul_one]

/-- `X^h → Y` is right minimal (weak form) when `End X = k`. -/
lemma univMapIn_rightMin (hX : homDim X X = 1) (φ : HomSp (X.pow (homDim X Y)) (X.pow (homDim X Y)))
    (hφ : HomSp.comp (univMapIn X Y) φ = 0) : φ = 0 := by
  refine HomSp.ext_powLeft X _ fun d => ?_
  rw [HomSp.zero_comp]
  refine HomSp.ext_powRight X _ fun c => ?_
  rw [HomSp.comp_zero]
  choose a ha using fun c' =>
    HomSp.eq_smul_id hX (HomSp.comp (powProj X _ c') (HomSp.comp φ (powIncl X _ d)))
  have key : ∑ c', a c' • homBasis X Y c' = 0 := by
    have h0 : HomSp.comp (univMapIn X Y) (HomSp.comp φ (powIncl X _ d)) = 0 := by
      rw [← HomSp.comp_assoc, hφ, HomSp.zero_comp]
    rw [univMapIn, HomSp.sum_comp] at h0
    have e : ∀ c', HomSp.comp (HomSp.comp (homBasis X Y c') (powProj X _ c'))
        (HomSp.comp φ (powIncl X _ d)) = a c' • homBasis X Y c' := by
      intro c'
      rw [HomSp.comp_assoc, ha c', HomSp.comp_smul, HomSp.comp_id]
    rw [Finset.sum_congr rfl fun c' _ => e c'] at h0
    exact h0
  rw [ha c, Fintype.linearIndependent_iff.1 (homBasis X Y).linearIndependent a key c, zero_smul]

/-- `X → Y^h` is left minimal (weak form) when `End Y = k`. -/
lemma univMapOut_leftMin (hY : homDim Y Y = 1) (φ : HomSp (Y.pow (homDim X Y)) (Y.pow (homDim X Y)))
    (hφ : HomSp.comp φ (univMapOut X Y) = 0) : φ = 0 := by
  refine HomSp.ext_powLeft Y _ fun d => ?_
  rw [HomSp.zero_comp]
  refine HomSp.ext_powRight Y _ fun c => ?_
  rw [HomSp.comp_zero]
  choose a ha using fun d' =>
    HomSp.eq_smul_id hY (HomSp.comp (powProj Y _ c) (HomSp.comp φ (powIncl Y _ d')))
  have key : ∑ d', a d' • homBasis X Y d' = 0 := by
    have h0 : HomSp.comp (powProj Y _ c) (HomSp.comp φ (univMapOut X Y)) = 0 := by
      rw [hφ, HomSp.comp_zero]
    rw [univMapOut, HomSp.comp_sum, HomSp.comp_sum] at h0
    have e : ∀ d', HomSp.comp (powProj Y _ c)
        (HomSp.comp φ (HomSp.comp (powIncl Y _ d') (homBasis X Y d'))) =
          a d' • homBasis X Y d' := by
      intro d'
      rw [← HomSp.comp_assoc φ, ← HomSp.comp_assoc, ha d', HomSp.smul_comp, HomSp.id_comp]
    rw [Finset.sum_congr rfl fun d' _ => e d'] at h0
    exact h0
  rw [ha d, Fintype.linearIndependent_iff.1 (homBasis X Y).linearIndependent a key d, zero_smul]

variable {X Y}

/-- **Riedtmann–Schofield** ([Hub, Prop 4, Cor 6], dual form) for `X^h → Y`, with the hypotheses
actually used: `End X = End Y = k` and `Ext¹(Y, X) = 0`. -/
theorem univMapIn_mono_or_epi_of (hX : homDim X X = 1) (hY : homDim Y Y = 1)
    (hYX : extDim1 Y X = 0) :
    (∀ i, Function.Injective ((univMapIn X Y).1 i)) ∨
      (∀ i, Function.Surjective ((univMapIn X Y).1 i)) :=
  mono_or_epi_of_rightMin hY (by rw [extDim1_pow_right, hYX, mul_zero]) _
    (univMapIn_rightMin X Y hX)

/-- **Riedtmann–Schofield** ([Hub, Prop 4, Cor 6]) for `X → Y^h`, with the hypotheses actually
used: `End X = End Y = k` and `Ext¹(Y, X) = 0`. -/
theorem univMapOut_mono_or_epi_of (hX : homDim X X = 1) (hY : homDim Y Y = 1)
    (hYX : extDim1 Y X = 0) :
    (∀ i, Function.Injective ((univMapOut X Y).1 i)) ∨
      (∀ i, Function.Surjective ((univMapOut X Y).1 i)) :=
  mono_or_epi_of_leftMin hX (by rw [extDim1_pow_left, hYX, mul_zero]) _
    (univMapOut_leftMin X Y hY)

/-- **Riedtmann–Schofield** (blueprint form): for an exceptional pair `(X, Y)` the universal map
`X^h → Y` is mono or epi. -/
theorem univMapIn_mono_or_epi (hX : IsExc X) (hY : IsExc Y)
    (hYX : homDim Y X = 0 ∧ extDim1 Y X = 0) :
    (∀ i, Function.Injective ((univMapIn X Y).1 i)) ∨
      (∀ i, Function.Surjective ((univMapIn X Y).1 i)) :=
  univMapIn_mono_or_epi_of hX.1 hY.1 hYX.2

/-- **Riedtmann–Schofield** (blueprint form): for an exceptional pair `(X, Y)` the universal map
`X → Y^h` is mono or epi. -/
theorem univMapOut_mono_or_epi (hX : IsExc X) (hY : IsExc Y)
    (hYX : homDim Y X = 0 ∧ extDim1 Y X = 0) :
    (∀ i, Function.Injective ((univMapOut X Y).1 i)) ∨
      (∀ i, Function.Surjective ((univMapOut X Y).1 i)) :=
  univMapOut_mono_or_epi_of hX.1 hY.1 hYX.2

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

variable {A B C : Rep k B0}

/-- `χ(M, B) = χ(M, A) + χ(M, C)` for `0 → A → B → C → 0`. -/
theorem SES.euler_post (E : SES A B C) (M : Rep k B0) :
    (homDim M B : ℤ) - extDim1 M B =
      ((homDim M A : ℤ) - extDim1 M A) + ((homDim M C : ℤ) - extDim1 M C) := by
  rw [euler_general, euler_general, euler_general, E.dimv_eq]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- `χ(B, M) = χ(A, M) + χ(C, M)` for `0 → A → B → C → 0`. -/
theorem SES.euler_pre (E : SES A B C) (M : Rep k B0) :
    (homDim B M : ℤ) - extDim1 B M =
      ((homDim A M : ℤ) - extDim1 A M) + ((homDim C M : ℤ) - extDim1 C M) := by
  rw [euler_general, euler_general, euler_general, E.dimv_eq]
  simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  ring

/-- Exceptional representations are nonzero: `dim X ≠ 0`. -/
theorem IsExc.dimv_ne_zero {X : Rep k B0} (hX : IsExc X) : X.dimv ≠ 0 := by
  intro h0
  have h := euler_general X X
  rw [h0, hX.1, hX.2] at h
  simp at h

end EulerSES

/-! ### Extensions from cocycles -/

section Cocycle

variable {X Y : Rep k B0}

/-- The extension of `X` by `Y` with cocycle `η ∈ C1 X Y`: `E_i = Y_i × X_i` and
`E_a (y, x) = (Y_a y + η_a x, X_a x)`, i.e. `E_a = [[Y_a, η_a], [0, X_a]]`. -/
def cocycleRep (η : C1 X Y) : Rep k B0 where
  V i := Y.V i × X.V i
  arr i j a := (Y.arr i j a).prodMap (X.arr i j a) +
    LinearMap.inl k (Y.V j) (X.V j) ∘ₗ η ⟨i, j, a⟩ ∘ₗ LinearMap.snd k (Y.V i) (X.V i)

@[simp] lemma cocycleRep_arr_fst (η : C1 X Y) (i j : Fin n) (a : Fin (B0 i j).toNat)
    (v : (cocycleRep η).V i) :
    ((cocycleRep η).arr i j a v).1 = Y.arr i j a v.1 + η ⟨i, j, a⟩ v.2 := rfl

@[simp] lemma cocycleRep_arr_snd (η : C1 X Y) (i j : Fin n) (a : Fin (B0 i j).toNat)
    (v : (cocycleRep η).V i) :
    ((cocycleRep η).arr i j a v).2 = X.arr i j a v.2 := by
  change X.arr i j a v.2 + 0 = _
  rw [add_zero]

/-- The inclusion `Y → E`, `y ↦ (y, 0)`. -/
def cocycleInl (η : C1 X Y) : HomSp Y (cocycleRep η) :=
  ⟨fun i => LinearMap.inl k (Y.V i) (X.V i), mem_HomSp.2 fun i j a => LinearMap.ext fun y => by
    refine Prod.ext ?_ ?_
    · change Y.arr i j a y + η ⟨i, j, a⟩ 0 = Y.arr i j a y
      rw [map_zero, add_zero]
    · change X.arr i j a 0 + 0 = 0
      rw [map_zero, add_zero]⟩

/-- The projection `E → X`, `(y, x) ↦ x`. -/
def cocycleSnd (η : C1 X Y) : HomSp (cocycleRep η) X :=
  ⟨fun i => LinearMap.snd k (Y.V i) (X.V i), mem_HomSp.2 fun i j a => LinearMap.ext fun v =>
    (cocycleRep_arr_snd η i j a v).symm⟩

/-- The short exact sequence `0 → Y → E → X → 0` of a cocycle. -/
def cocycleSES (η : C1 X Y) : SES Y (cocycleRep η) X where
  f := cocycleInl η
  g := cocycleSnd η
  inj _ := LinearMap.inl_injective
  surj _ := LinearMap.snd_surjective
  exact _ := Function.Exact.inl_snd

@[simp] lemma cocycleSES_f (η : C1 X Y) : (cocycleSES η).f = cocycleInl η := rfl
@[simp] lemma cocycleSES_g (η : C1 X Y) : (cocycleSES η).g = cocycleSnd η := rfl

/-- The class of the cocycle extension is `[η]` (no sign; section `x ↦ (0, x)`). -/
theorem cocycleSES_extClass (η : C1 X Y) :
    (cocycleSES η).extClass = Submodule.Quotient.mk η := by
  refine (cocycleSES η).extClass_eq (s := fun i => LinearMap.inr k (Y.V i) (X.V i))
    (fun _ => rfl) ?_
  funext p
  refine LinearMap.ext fun x => ?_
  obtain ⟨i, j, a⟩ := p
  refine Prod.ext ?_ ?_
  · change η ⟨i, j, a⟩ x = (Y.arr i j a 0 + η ⟨i, j, a⟩ x) - 0
    rw [map_zero, zero_add, sub_zero]
  · change (0 : X.V j) = (X.arr i j a x + 0) - X.arr i j a x
    rw [add_zero, sub_self]

/-- The cocycle extension splits iff the class of the cocycle is `0`. -/
theorem cocycleSES_split_iff (η : C1 X Y) :
    (∃ σ : HomSp X (cocycleRep η), HomSp.comp (cocycleSnd η) σ = HomSp.id X) ↔
      (Submodule.Quotient.mk η : ExtSp X Y) = 0 := by
  rw [← cocycleSES_extClass]
  exact (cocycleSES η).extClass_eq_zero_iff.symm

/-- Every class in `Ext¹(X, Y)` is the class of a short exact sequence `0 → Y → E → X → 0`. -/
theorem exists_ses_extClass (ξ : ExtSp X Y) :
    ∃ η : C1 X Y, (cocycleSES η).extClass = ξ := by
  obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  exact ⟨η, cocycleSES_extClass η⟩

/-- **Pushout** of the cocycle extension of `η` along `φ : Y → Y'`: the morphism
`E(η) → E(φ ∘ η)`, `(y, x) ↦ (φ y, x)`. -/
def cocyclePushMap {Y' : Rep k B0} (φ : HomSp Y Y') (η : C1 X Y) :
    HomSp (cocycleRep η) (cocycleRep (postC1 X φ.1 η)) :=
  ⟨fun i => (φ.1 i).prodMap LinearMap.id, mem_HomSp.2 fun i j a => LinearMap.ext fun v => by
    refine Prod.ext ?_ ?_
    · change Y'.arr i j a (φ.1 i v.1) + φ.1 j (η ⟨i, j, a⟩ v.2) =
        φ.1 j (Y.arr i j a v.1 + η ⟨i, j, a⟩ v.2)
      rw [map_add, HomSp.comm]
    · change X.arr i j a v.2 + 0 = X.arr i j a v.2 + 0
      rfl⟩

/-- **Pullback** of the cocycle extension of `η` along `ψ : X' → X`: the morphism
`E(η ∘ ψ) → E(η)`, `(y, x') ↦ (y, ψ x')`. -/
def cocyclePullMap {X' : Rep k B0} (ψ : HomSp X' X) (η : C1 X Y) :
    HomSp (cocycleRep (preC1 Y ψ.1 η)) (cocycleRep η) :=
  ⟨fun i => LinearMap.id.prodMap (ψ.1 i), mem_HomSp.2 fun i j a => LinearMap.ext fun v => by
    refine Prod.ext ?_ ?_
    · rfl
    · change X.arr i j a (ψ.1 i v.2) + 0 = ψ.1 j (X'.arr i j a v.2 + 0)
      rw [add_zero, add_zero, HomSp.comm]⟩

lemma cocyclePushMap_comp_inl {Y' : Rep k B0} (φ : HomSp Y Y') (η : C1 X Y) :
    HomSp.comp (cocyclePushMap φ η) (cocycleInl η) =
      HomSp.comp (cocycleInl (postC1 X φ.1 η)) φ :=
  HomSp.ext' fun _ _ => rfl

lemma cocycleSnd_comp_pushMap {Y' : Rep k B0} (φ : HomSp Y Y') (η : C1 X Y) :
    HomSp.comp (cocycleSnd (postC1 X φ.1 η)) (cocyclePushMap φ η) = cocycleSnd η := rfl

lemma cocyclePullMap_comp_inl {X' : Rep k B0} (ψ : HomSp X' X) (η : C1 X Y) :
    HomSp.comp (cocyclePullMap ψ η) (cocycleInl (preC1 Y ψ.1 η)) = cocycleInl η :=
  HomSp.ext' fun i _ => Prod.ext rfl (map_zero (ψ.1 i))

lemma cocycleSnd_comp_pullMap {X' : Rep k B0} (ψ : HomSp X' X) (η : C1 X Y) :
    HomSp.comp (cocycleSnd η) (cocyclePullMap ψ η) =
      HomSp.comp ψ (cocycleSnd (preC1 Y ψ.1 η)) := rfl

/-- The class of the pushout extension is `φ_* [η]`. -/
lemma cocycleSES_extClass_push {Y' : Rep k B0} (φ : HomSp Y Y') (η : C1 X Y) :
    (cocycleSES (postC1 X φ.1 η)).extClass = extPost X φ (cocycleSES η).extClass := by
  rw [cocycleSES_extClass, cocycleSES_extClass, extPost_mk]

/-- The class of the pullback extension is `ψ^* [η]`. -/
lemma cocycleSES_extClass_pull {X' : Rep k B0} (ψ : HomSp X' X) (η : C1 X Y) :
    (cocycleSES (preC1 Y ψ.1 η)).extClass = extPre Y ψ (cocycleSES η).extClass := by
  rw [cocycleSES_extClass, cocycleSES_extClass, extPre_mk]

end Cocycle

/-! ### Universal extensions -/

section UnivExt

variable (X Y : Rep k B0)

/-- The basis of `Ext¹(X, Y)` used for the universal extensions. -/
noncomputable abbrev extBasis : Basis (Fin (extDim1 X Y)) k (ExtSp X Y) :=
  Module.finBasis k (ExtSp X Y)

/-- Cocycles representing `extBasis X Y`. -/
noncomputable def extLift (c : Fin (extDim1 X Y)) : C1 X Y :=
  (Submodule.Quotient.mk_surjective _ (extBasis X Y c)).choose

lemma mk_extLift (c : Fin (extDim1 X Y)) :
    (Submodule.Quotient.mk (extLift X Y c) : ExtSp X Y) = extBasis X Y c :=
  (Submodule.Quotient.mk_surjective _ (extBasis X Y c)).choose_spec

/-- The cocycle of `0 → Y → U → X^e → 0`: `θ_a (x_c)_c = Σ_c (η_c)_a x_c`. -/
noncomputable def univCocycleR : C1 (X.pow (extDim1 X Y)) Y := fun p =>
  ∑ c, extLift X Y c p ∘ₗ (LinearMap.proj c : (Fin (extDim1 X Y) → X.V p.1) →ₗ[k] X.V p.1)

/-- The cocycle of `0 → Y^e → U → X → 0`: `θ_a x = ((η_c)_a x)_c`. -/
noncomputable def univCocycleL : C1 X (Y.pow (extDim1 X Y)) := fun p =>
  LinearMap.pi fun c => extLift X Y c p

/-- The middle term of the universal extension `0 → Y → U → X^e → 0`, `e = dim Ext¹(X, Y)`. -/
noncomputable abbrev univExtRObj : Rep k B0 := cocycleRep (univCocycleR X Y)

/-- The **universal extension** `0 → Y → U → X^e → 0`, `e = dim Ext¹(X, Y)`: its connecting map
`Hom(X, X^e) → Ext¹(X, Y)` is onto (`connPost_univExtR_surjective`), and an isomorphism if
`End X = k`. -/
noncomputable def univExtR : SES Y (univExtRObj X Y) (X.pow (extDim1 X Y)) :=
  cocycleSES (univCocycleR X Y)

/-- The middle term of the universal extension `0 → Y^e → U → X → 0`, `e = dim Ext¹(X, Y)`. -/
noncomputable abbrev univExtLObj : Rep k B0 := cocycleRep (univCocycleL X Y)

/-- The **universal extension** `0 → Y^e → U → X → 0`, `e = dim Ext¹(X, Y)`: its connecting map
`Hom(Y^e, Y) → Ext¹(X, Y)` is onto (`connPre_univExtL_surjective`), and an isomorphism if
`End Y = k`. -/
noncomputable def univExtL : SES (Y.pow (extDim1 X Y)) (univExtLObj X Y) X :=
  cocycleSES (univCocycleL X Y)

lemma connPost_univExtR_powIncl (c : Fin (extDim1 X Y)) :
    connPost (univExtR X Y) X (powIncl X _ c) = extBasis X Y c := by
  rw [SES.connPost_eq, univExtR, cocycleSES_extClass, extPre_mk, ← mk_extLift]
  congr 1
  funext p
  refine LinearMap.ext fun x => ?_
  change (∑ c', extLift X Y c' p ∘ₗ (LinearMap.proj c' : (Fin (extDim1 X Y) → X.V p.1) →ₗ[k] _))
    (Pi.single c x) = extLift X Y c p x
  rw [LinearMap.coe_sum, Finset.sum_apply, Finset.sum_eq_single c]
  · simp
  · intro c' _ hc'
    simp [Pi.single_eq_of_ne hc']
  · intro h; exact absurd (Finset.mem_univ c) h

lemma connPre_univExtL_powProj (c : Fin (extDim1 X Y)) :
    connPre (univExtL X Y) Y (powProj Y _ c) = -extBasis X Y c := by
  rw [SES.connPre_eq, univExtL, cocycleSES_extClass, extPost_mk, ← mk_extLift]
  rfl

/-- The connecting map of the universal extension `0 → Y → U → X^e → 0` is onto. -/
theorem connPost_univExtR_surjective : Function.Surjective (connPost (univExtR X Y) X) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (extBasis X Y).span_eq, Submodule.span_le]
  rintro _ ⟨c, rfl⟩
  exact ⟨powIncl X _ c, connPost_univExtR_powIncl X Y c⟩

/-- With `End X = k`, the connecting map `Hom(X, X^e) → Ext¹(X, Y)` is an isomorphism. -/
theorem connPost_univExtR_bijective (hX : homDim X X = 1) :
    Function.Bijective (connPost (univExtR X Y) X) := by
  have hs := connPost_univExtR_surjective X Y
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs, hs⟩
  change homDim X (X.pow _) = extDim1 X Y
  rw [homDim_pow_right, hX, mul_one]

/-- The connecting map of the universal extension `0 → Y^e → U → X → 0` is onto. -/
theorem connPre_univExtL_surjective : Function.Surjective (connPre (univExtL X Y) Y) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (extBasis X Y).span_eq, Submodule.span_le]
  rintro _ ⟨c, rfl⟩
  exact ⟨-powProj Y _ c, by rw [map_neg, connPre_univExtL_powProj, neg_neg]⟩

/-- With `End Y = k`, the connecting map `Hom(Y^e, Y) → Ext¹(X, Y)` is an isomorphism. -/
theorem connPre_univExtL_bijective (hY : homDim Y Y = 1) :
    Function.Bijective (connPre (univExtL X Y) Y) := by
  have hs := connPre_univExtL_surjective X Y
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs, hs⟩
  change homDim (Y.pow _) Y = extDim1 X Y
  rw [homDim_pow_left, hY, mul_one]

/-- `Hom(X, U) ≅ Hom(X, Y)` for the universal extension `0 → Y → U → X^e → 0` (`End X = k`). -/
theorem homDim_univExtR (hX : homDim X X = 1) : homDim X (univExtRObj X Y) = homDim X Y :=
  finrank_eq_of_exact_inj ((univExtR X Y).homPost_injective X) ((univExtR X Y).exact_homPost X)
    ((univExtR X Y).exact_homPost_connPost X) (connPost_univExtR_bijective X Y hX).1

/-- `Ext¹(X, U) ≅ Ext¹(X, X^e)` for the universal extension `0 → Y → U → X^e → 0`. -/
theorem extDim1_univExtR :
    extDim1 X (univExtRObj X Y) = extDim1 X Y * extDim1 X X := by
  rw [← extDim1_pow_right]
  exact finrank_eq_of_exact_surj (connPost_univExtR_surjective X Y)
    ((univExtR X Y).exact_connPost_extPost X) ((univExtR X Y).exact_extPost X)
    ((univExtR X Y).extPost_surjective X)

/-- `Hom(U, Y) ≅ Hom(X, Y)` for the universal extension `0 → Y^e → U → X → 0` (`End Y = k`). -/
theorem homDim_univExtL (hY : homDim Y Y = 1) : homDim (univExtLObj X Y) Y = homDim X Y :=
  finrank_eq_of_exact_inj ((univExtL X Y).homPre_injective Y) ((univExtL X Y).exact_homPre Y)
    ((univExtL X Y).exact_homPre_connPre Y) (connPre_univExtL_bijective X Y hY).1

/-- `Ext¹(U, Y) ≅ Ext¹(Y^e, Y)` for the universal extension `0 → Y^e → U → X → 0`. -/
theorem extDim1_univExtL :
    extDim1 (univExtLObj X Y) Y = extDim1 X Y * extDim1 Y Y := by
  rw [← extDim1_pow_left]
  exact finrank_eq_of_exact_surj (connPre_univExtL_surjective X Y)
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
def homExtArrow (E : Fin m → Rep k B0) (a b : Fin m) : Prop :=
  a ≠ b ∧ (homDim (E a) (E b) ≠ 0 ∨ extDim1 (E b) (E a) ≠ 0)

namespace HomExt

variable (E : Fin m → Rep k B0)

/-- An m-arrow: a monomorphism `E a ↪ E b`, with `a < b`. -/
def MArr (a b : Fin m) : Prop :=
  a < b ∧ ∃ f : HomSp (E a) (E b), ∀ i, Function.Injective (f.1 i)

/-- An e-arrow: an epimorphism `E a ↠ E b`, with `a < b`. -/
def EArr (a b : Fin m) : Prop :=
  a < b ∧ ∃ f : HomSp (E a) (E b), ∀ i, Function.Surjective (f.1 i)

/-- An x-arrow: `Ext¹(E b, E a) ≠ 0`, with `b < a`. -/
def XArr (a b : Fin m) : Prop :=
  b < a ∧ extDim1 (E b) (E a) ≠ 0

/-- Normal forms of paths: `m`, `m? x⁺` or `m? x* e`. -/
def NF (a b : Fin m) : Prop :=
  MArr E a b ∨ (∃ p, Relation.ReflGen (MArr E) a p ∧ Relation.TransGen (XArr E) p b) ∨
    ∃ p q, Relation.ReflGen (MArr E) a p ∧ Relation.ReflTransGen (XArr E) p q ∧ EArr E q b

variable {E}

/-- [BRT1, L 1.3 (b)]. -/
lemma MArr.trans {a b c : Fin m} (h1 : MArr E a b) (h2 : MArr E b c) : MArr E a c := by
  obtain ⟨hab, f, hf⟩ := h1
  obtain ⟨hbc, g, hg⟩ := h2
  exact ⟨hab.trans hbc, HomSp.comp g f, fun i => (hg i).comp (hf i)⟩

/-- [BRT1, L 1.3 (c)]. -/
lemma EArr.trans {a b c : Fin m} (h1 : EArr E a b) (h2 : EArr E b c) : EArr E a c := by
  obtain ⟨hab, f, hf⟩ := h1
  obtain ⟨hbc, g, hg⟩ := h2
  exact ⟨hab.trans hbc, HomSp.comp g f, fun i => (hg i).comp (hf i)⟩

lemma XArr.transGen_lt {a b : Fin m} (h : Relation.TransGen (XArr E) a b) : b < a := by
  induction h with
  | single h => exact h.1
  | tail _ h ih => exact h.1.trans ih

variable (hE : (∀ a, IsExc (E a)) ∧ ∀ a b, a < b → homDim (E b) (E a) = 0 ∧ extDim1 (E b) (E a) = 0)
include hE

lemma lt_of_extDim1_ne_zero {a c : Fin m} (h : extDim1 (E c) (E a) ≠ 0) : c < a := by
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
    rcases mono_or_epi (hE.1 a).1 (hE.1 b).1 (hE.2 a b hlt).2 f hf with h1 | h1
    · exact Or.inl ⟨hlt, f, h1⟩
    · exact Or.inr (Or.inl ⟨hlt, f, h1⟩)
  · exact Or.inr (Or.inr ⟨lt_of_extDim1_ne_zero hE hx, hx⟩)

/-- [BRT1, L 1.3 (d)]: `e x ⇒ x`. -/
lemma EArr.xArr {a b c : Fin m} (h1 : EArr E a b) (h2 : XArr E b c) : XArr E a c := by
  obtain ⟨_, f, hf⟩ := h1
  have hle := extDim1_le_of_surjective (E c) f hf
  have hne : extDim1 (E c) (E a) ≠ 0 := fun h0 => h2.2 (Nat.le_zero.1 (h0 ▸ hle))
  exact ⟨lt_of_extDim1_ne_zero hE hne, hne⟩

/-- [BRT1, L 1.3 (e)]: `x m ⇒ x`. -/
lemma XArr.mArr {a b c : Fin m} (h1 : XArr E a b) (h2 : MArr E b c) : XArr E a c := by
  obtain ⟨_, f, hf⟩ := h2
  have hle := extDim1_le_of_injective (E a) f hf
  have hne : extDim1 (E c) (E a) ≠ 0 := fun h0 => h1.2 (Nat.le_zero.1 (h0 ▸ hle))
  exact ⟨lt_of_extDim1_ne_zero hE hne, hne⟩

/-- [BRT1, L 1.3 (a)]: no e-arrow is followed by an m-arrow. (The composite `E a ↠ E b ↪ E c` is
nonzero, hence mono or epi by Happel–Ringel; then `E a → E b` or `E b → E c` is bijective, which
contradicts the Euler form: `χ(E b, E a) = 0 ≠ 1 = χ(E a, E a)`.) -/
lemma not_EArr_MArr {a b c : Fin m} (h1 : EArr E a b) (h2 : MArr E b c) : False := by
  obtain ⟨hab, p, hp⟩ := h1
  obtain ⟨hbc, q, hq⟩ := h2
  have hg : HomSp.comp q p ≠ 0 := by
    intro h0
    apply HomSp.id_ne_zero (hE.1 b).1
    refine HomSp.ext' fun i y => ?_
    obtain ⟨x, rfl⟩ := hp i y
    apply hq i
    have := LinearMap.congr_fun (congrFun (congrArg Subtype.val h0) i) x
    change q.1 i (p.1 i x) = q.1 i 0
    rw [map_zero]
    exact this
  rcases mono_or_epi (hE.1 a).1 (hE.1 c).1 (hE.2 a c (hab.trans hbc)).2 _ hg with h | h
  · have hpi : ∀ i, Function.Injective (p.1 i) := fun i =>
      Function.Injective.of_comp (f := ⇑(q.1 i)) (h i)
    have hd : (E a).dimv = (E b).dimv :=
      le_antisymm (dimv_le_of_injective p hpi) (dimv_le_of_surjective p hp)
    have h1 := euler_general (E b) (E a)
    have h2 := euler_general (E a) (E a)
    rw [hd] at h1 h2
    have h3 := h1.trans h2.symm
    rw [(hE.2 a b hab).1, (hE.2 a b hab).2, (hE.1 a).1, (hE.1 a).2] at h3
    norm_num at h3
  · have hqs : ∀ i, Function.Surjective (q.1 i) := fun i =>
      Function.Surjective.of_comp (g := ⇑(p.1 i)) (h i)
    have hd : (E b).dimv = (E c).dimv :=
      le_antisymm (dimv_le_of_injective q hq) (dimv_le_of_surjective q hqs)
    have h1 := euler_general (E c) (E b)
    have h2 := euler_general (E b) (E b)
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
theorem homExt_acyclic {E : Fin m → Rep k B0}
    (hE : (∀ a, IsExc (E a)) ∧ ∀ a b, a < b → homDim (E b) (E a) = 0 ∧ extDim1 (E b) (E a) = 0) :
    ∀ a, ¬ Relation.TransGen (homExtArrow E) a a := by
  intro a h
  have key : ∀ b, Relation.TransGen (homExtArrow E) a b → HomExt.NF E a b := by
    intro b hb
    induction hb with
    | single h => exact HomExt.NF.single hE h
    | tail _ h ih => exact ih.tail hE h
  exact HomExt.NF.irrefl hE (key a h)


/-- `homExt_acyclic` for an exceptional sequence of shifted objects (shifts play no role). -/
theorem IsExcSeq.homExt_acyclic {E : Fin m → SRep k B0} (hE : IsExcSeq E) :
    ∀ a, ¬ Relation.TransGen (homExtArrow fun b => (E b).X) a a :=
  _root_.QuiverMutation.ST.homExt_acyclic hE

end HomExt

end QuiverMutation.ST
