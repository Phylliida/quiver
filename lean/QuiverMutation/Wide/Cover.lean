import QuiverMutation.Wide.Fitting

/-!
# Projective covers of simple objects of a wide subcategory (Route A, Step D′)

Let `W` be wide, `P` an indecomposable projective of `W` and `f : P → S` a nonzero map to a
`W`-simple `S` (a *cover* of `S`).

* `IsWProj.lift`: maps out of a `W`-projective lift along surjections in `W`.
* `exists_cover`: every `W`-simple has a cover, if `W` has a projective generator.
* `IsIndec.cover_factor`: every nonzero map `P → S'` to a `W`-simple factors as `ψ ∘ f`
  (so `S` is the unique simple top of `P`). Proof: if `g` kills `ker f` it factors (exactness of
  `Hom(-, S')`); otherwise `ker f → S'` is onto, `g` lifts to `P → ker f`, and Fitting's lemma
  makes `ker f ↪ P` onto, so `f = 0`.
* `IsIndec.homDim_cover_of_not_iso`: `Hom(P, S') = 0` for `S' ≇ S`;
  `IsIndec.homDim_cover_self`: `dim Hom(P, S) = dim End S`.
* `IsIndec.tdim_le_of_cover`: covers are minimal: a `W`-projective `R` mapping nonzero to `S` has
  `tdim P ≤ tdim R`.
* `tdim_lt_of_ext`: if `Pa`, `Pb` cover `Sa`, `Sb` and `Ext¹(Sa, Sb) ≠ 0`, then
  `tdim Pb < tdim Pa` (`ker (Pa → Sa)` is `W`-projective and maps onto `Sb`). This orders the
  `Ext¹`-quiver of the simples.
-/

namespace QuiverMutation.ST

open Module

variable {n : ℕ} {k : Type} [Field k] {B0 : Mat n}

section Cover

variable {W : Rep k B0 → Prop} (hW : IsWide W)
include hW

/-- Maps out of a `W`-projective lift along surjections between objects of `W`. -/
theorem IsWProj.lift {P Y Z : Rep k B0} (hP : IsWProj W P) (hY : W Y) (hZ : W Z) (q : HomSp Y Z)
    (hq : ∀ i, Function.Surjective (q.1 i)) (h : HomSp P Z) :
    ∃ h' : HomSp P Y, HomSp.comp q h' = h := by
  have h0 : connPost (kerSES q hq) P h = 0 := extDim1_eq_zero_iff.1 (hP.2 _ (hW.ker q hY hZ)) _
  obtain ⟨h', e⟩ := ((kerSES q hq).exact_homPost_connPost P h).1 h0
  exact ⟨h', e⟩

omit hW in
/-- Subobjects of `W`-projectives that lie in `W` are `W`-projective (hereditary). -/
theorem IsWProj.of_injective {P Y : Rep k B0} (hP : IsWProj W P) (hY : W Y) (ι : HomSp Y P)
    (hι : ∀ i, Function.Injective (ι.1 i)) : IsWProj W Y :=
  ⟨hY, fun N hN => Nat.le_zero.1 ((extDim1_le_of_injective N ι hι).trans_eq (hP.2 N hN))⟩

/-- Every `W`-simple has a cover, if `W` has a projective generator. -/
theorem exists_cover {G S : Rep k B0} (hG : IsWProjGen W G) (hS : IsWSimple W S) :
    ∃ P : Rep k B0, IsIndec P ∧ IsWProj W P ∧ ∃ f : HomSp P S, f ≠ 0 := by
  have h : homDim G S ≠ 0 := fun h0 => hS.2.1 (hG.2 S hS.1 h0)
  obtain ⟨f, hf⟩ := exists_ne_zero_of_homDim_ne_zero h
  exact exists_indec_cover hW hG.1 f hf

variable {P S : Rep k B0} (hP : IsIndec P) (hPp : IsWProj W P) (hS : IsWSimple W S)
  (f : HomSp P S) (hf : f ≠ 0)
include hP hPp hS hf

/-- A nonzero map from an indecomposable `W`-projective to a `W`-simple factors through any other
such map. -/
theorem IsIndec.cover_factor {S' : Rep k B0} (hS' : IsWSimple W S') (g : HomSp P S') (hg : g ≠ 0) :
    ∃ ψ : HomSp S S', HomSp.comp ψ f = g := by
  have hfs := hS.surjective_of_ne_zero hW hPp.1 f hf
  have hK : W (kerRep f) := hW.ker f hPp.1 hS.1
  by_cases h0 : HomSp.comp g (kerIncl f) = 0
  · obtain ⟨ψ, hψ⟩ := ((kerSES f hfs).exact_homPre S' g).1 h0
    exact ⟨ψ, hψ⟩
  · exfalso
    have hgs := hS'.surjective_of_ne_zero hW hK _ h0
    obtain ⟨ψ, hψ⟩ := IsWProj.lift hW hPp hK hS'.1 _ hgs g
    have hb := hP.bijective_of_comp_eq hg (φ := HomSp.comp (kerIncl f) ψ)
      (by rw [← HomSp.comp_assoc]; exact hψ)
    refine hf (HomSp.ext' fun i x => ?_)
    obtain ⟨y, hy⟩ := (hb i).2 x
    rw [← hy, HomSp.zero_apply]
    exact LinearMap.mem_ker.1 (ψ.1 i y).2

/-- `Hom(P, S') = 0` for `W`-simples `S' ≇ S`. -/
theorem IsIndec.homDim_cover_of_not_iso {S' : Rep k B0} (hS' : IsWSimple W S')
    (hiso : IsEmpty (RepIso S S')) : homDim P S' = 0 := by
  rw [homDim_eq_zero_iff]
  intro g
  by_contra hg
  obtain ⟨ψ, hψ⟩ := hP.cover_factor hW hPp hS f hf hS' g hg
  have hψ0 : ψ ≠ 0 := by
    rintro rfl
    exact hg (by rw [← hψ, HomSp.zero_comp])
  exact hiso.false (RepIso.ofBij ψ (hS.bijective_of_ne_zero hW hS' ψ hψ0))

/-- `dim Hom(P, S) = dim End S`. -/
theorem IsIndec.homDim_cover_self : homDim P S = homDim S S := by
  have hfs := hS.surjective_of_ne_zero hW hPp.1 f hf
  refine ((LinearEquiv.ofBijective (homPre S f)
    ⟨homPre_injective S f hfs, fun g => ?_⟩).finrank_eq).symm
  by_cases hg : g = 0
  · exact ⟨0, by rw [hg, map_zero]⟩
  · obtain ⟨ψ, hψ⟩ := hP.cover_factor hW hPp hS f hf hS g hg
    exact ⟨ψ, hψ⟩

/-- Covers are minimal: a `W`-projective `R` with a nonzero map to `S` has `tdim P ≤ tdim R`. -/
theorem IsIndec.tdim_le_of_cover {R : Rep k B0} (hR : IsWProj W R) (r : HomSp R S) (hr : r ≠ 0) :
    P.tdim ≤ R.tdim := by
  have hfs := hS.surjective_of_ne_zero hW hPp.1 f hf
  have hrs := hS.surjective_of_ne_zero hW hR.1 r hr
  obtain ⟨α, hα⟩ := IsWProj.lift hW hPp hR.1 hS.1 r hrs f
  obtain ⟨β, hβ⟩ := IsWProj.lift hW hR hPp.1 hS.1 f hfs r
  have hb := hP.bijective_of_comp_eq hf (φ := HomSp.comp β α)
    (by rw [← HomSp.comp_assoc, hβ, hα])
  unfold Rep.tdim
  refine Finset.sum_le_sum fun i _ => LinearMap.finrank_le_finrank_of_injective (f := α.1 i) ?_
  have := (hb i).1
  rw [HomSp.comp_apply, LinearMap.coe_comp] at this
  exact this.of_comp

omit hP in
/-- If `Pa → Sa`, `Pb → Sb` are covers and `Ext¹(Sa, Sb) ≠ 0`, then `tdim Pb < tdim Pa`
(`Pa` need not be indecomposable). -/
theorem tdim_lt_of_ext {Pb Sb : Rep k B0} (hPb : IsIndec Pb) (hPbp : IsWProj W Pb)
    (hSb : IsWSimple W Sb) (fb : HomSp Pb Sb) (hfb : fb ≠ 0) (hext : extDim1 S Sb ≠ 0) :
    Pb.tdim < P.tdim := by
  have hfs := hS.surjective_of_ne_zero hW hPp.1 f hf
  have hRp : IsWProj W (kerRep f) :=
    hPp.of_injective (hW.ker f hPp.1 hS.1) (kerIncl f) (kerIncl_injective f)
  have h1 := (kerSES f hfs).extDim1_pre_C Sb
  rw [hPp.2 Sb hSb.1, add_zero] at h1
  obtain ⟨r, hr⟩ := exists_ne_zero_of_homDim_ne_zero (show homDim (kerRep f) Sb ≠ 0 by omega)
  have hle := hPb.tdim_le_of_cover hW hPbp hSb fb hfb hRp r hr
  have htd := (kerSES f hfs).tdim_eq
  have hS0 : S.tdim ≠ 0 := fun h => hS.2.1 ((isZeroRep_iff_tdim _).2 h)
  omega

end Cover

end QuiverMutation.ST
