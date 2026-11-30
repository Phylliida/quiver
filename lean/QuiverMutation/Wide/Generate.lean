import QuiverMutation.Wide.SimpleSystem

/-!
# The one-step lemma and generation by exceptional sequences (Route A, Steps D′–E)

Setting: `B0` skew and upper labelled, `W` wide with a projective generator and a saturated class
lattice, `E ∈ W` exceptional.

* `IsSat.inf_rperp`: `W ∩ E^⊥` again has a saturated class lattice (and a projective generator by
  `IsWProjGen.refl`).
* `finrank_classLat_eq_card`: the rank `finrank ℤ L(W)` is the size of any simple system.
* `finrank_classLat_inf_rperp`: `rank (W ∩ E^⊥) + 1 = rank W`.
* **`generate`**: an exceptional sequence of modules in `W` of length `rank W` generates `W`
  (`W ⊆ C(X)`; induction on the length, with `IsWide.wideGen_refl` for the last term).
-/

namespace QuiverMutation.ST

open Module

variable {n : ℕ} {k : Type} [Field k] {B0 : Mat n}

/-- The rank of a full subcategory: the rank of its class lattice. -/
noncomputable def wRank (W : Rep k B0 → Prop) : ℕ := finrank ℤ (classLat W)

/-- The rank is the size of any simple system. -/
theorem wRank_eq_card {W : Rep k B0 → Prop} {m : ℕ} {S : Fin m → Rep k B0}
    (hS : IsSimpleSystem W S) : wRank W = m := by
  rw [wRank, ← hS.span, finrank_span_eq_card hS.linIndep, Fintype.card_fin]

theorem wRank_top : wRank (fun _ : Rep k B0 => True) = n := by
  rw [wRank, classLat_top, finrank_top, Module.finrank_fin_fun]

theorem isSat_top : IsSat (fun _ : Rep k B0 => True) := by
  intro x d _ _
  rw [classLat_top]
  trivial

section OneStep

variable (hskew : IsSkew B0) (hup : UpperLabelled B0) {W : Rep k B0 → Prop} (hW : IsWide W)
  {E : Rep k B0} (hEW : W E) (hE : IsExc E)
include hskew hup hW hEW hE

/-- Saturation passes to `W ∩ E^⊥`. -/
theorem IsSat.inf_rperp (hsat : IsSat W) : IsSat fun N => W N ∧ rperp E N := by
  intro x d hd hx
  rw [classLat_inf_rperp hW hEW hE hskew hup] at hx ⊢
  refine ⟨hsat x d hd hx.1, ?_⟩
  have h := LinearMap.mem_ker.1 hx.2
  rw [map_smul, smul_eq_mul] at h
  exact LinearMap.mem_ker.2 ((mul_eq_zero.1 h).resolve_left hd)

/-- The rank drops by one: `rank (W ∩ E^⊥) + 1 = rank W` (given a simple system of `W ∩ E^⊥`). -/
theorem wRank_inf_rperp {m : ℕ} {S : Fin m → Rep k B0}
    (hS : IsSimpleSystem (fun N => W N ∧ rperp E N) S) :
    wRank (fun N => W N ∧ rperp E N) + 1 = wRank W := by
  rw [wRank_eq_card hS]
  let v : Fin (m + 1) → Vec n := Fin.snoc (α := fun _ => Vec n) (fun a => (S a).dimv) E.dimv
  have hchi : ∀ a, chiL (companion B0) E.dimv (S a).dimv = 0 := fun a =>
    bil_dimv_of_rperp hskew hup (hS.simple a).1.2
  have hli : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_castSucc] at hg
    simp only [v, Fin.snoc_castSucc, Fin.snoc_last] at hg
    have hlast : g (Fin.last m) = 0 := by
      have h := congrArg (chiL (companion B0) E.dimv) hg
      rw [map_add, map_sum, map_smul, chiL_apply, bil_dimv_self hE hskew hup, map_zero] at h
      simp only [map_smul, hchi, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add,
        mul_one] at h
      exact h
    rw [hlast, zero_smul, add_zero] at hg
    have hrest := Fintype.linearIndependent_iff.1 hS.linIndep _ hg
    intro a
    rcases Fin.eq_castSucc_or_eq_last a with ⟨a, rfl⟩ | rfl
    · exact hrest a
    · exact hlast
  have hspan : Submodule.span ℤ (Set.range v) = classLat W := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨a, rfl⟩
      rcases Fin.eq_castSucc_or_eq_last a with ⟨a, rfl⟩ | rfl
      · simp only [v, Fin.snoc_castSucc]
        exact dimv_mem_classLat (hS.simple a).1.1
      · simp only [v, Fin.snoc_last]
        exact dimv_mem_classLat hEW
    · refine (classLat_le_sup hW hEW hE).trans (sup_le ?_ ?_)
      · rw [← hS.span]
        refine Submodule.span_mono ?_
        rintro _ ⟨a, rfl⟩
        exact ⟨Fin.castSucc a, by simp [v]⟩
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact Submodule.subset_span ⟨Fin.last m, by simp [v]⟩
  rw [wRank, ← hspan, finrank_span_eq_card hli, Fintype.card_fin]

end OneStep

/-- **Generation**: in a wide `W` with a projective generator and a saturated class lattice, an
exceptional sequence of modules `X ⊆ W` of length `rank W` generates `W`. -/
theorem generate (hskew : IsSkew B0) (hup : UpperLabelled B0) :
    ∀ (m : ℕ) {W : Rep k B0 → Prop} (_ : IsWide W) {G : Rep k B0} (_ : IsWProjGen W G)
      (_ : IsSat W) (_ : wRank W = m) {X : Fin m → Rep k B0} (_ : ∀ a, W (X a))
      (_ : IsExcSeq fun a => (⟨X a, 0⟩ : SRep k B0)) (M : Rep k B0), W M → wideSpan X M := by
  intro m
  induction m with
  | zero =>
    intro W hW G hG hsat hrk X _ _ M hM
    obtain ⟨m', S, hS⟩ := exists_simpleSystem hW hG hsat
    have hm' : m' = 0 := by rw [← wRank_eq_card hS, hrk]
    subst hm'
    obtain ⟨c, hc⟩ := (hS.filt M hM).dimv_eq_sum
    refine wideSpan_zero X ?_
    rw [IsZeroRep, hc]
    simp
  | succ m ih =>
    intro W hW G hG hsat hrk X hXW hX M hM
    set E := X (Fin.last m)
    have hE : IsExc E := hX.1 (Fin.last m)
    have hEW : W E := hXW _
    have hW' := hW.inf (isWide_rperp E)
    have hG' := IsWProjGen.refl hW hEW hE hG
    have hsat' := IsSat.inf_rperp hskew hup hW hEW hE hsat
    obtain ⟨m', S', hS'⟩ := exists_simpleSystem hW' hG' hsat'
    have hrk' : wRank (fun N => W N ∧ rperp E N) = m := by
      have := wRank_inf_rperp hskew hup hW hEW hE hS'
      omega
    have hX' : ∀ a : Fin m, W (X (Fin.castSucc a)) ∧ rperp E (X (Fin.castSucc a)) := fun a =>
      ⟨hXW _, (hX.2 (Fin.castSucc a) (Fin.last m) (Fin.castSucc_lt_last a))⟩
    have hXe : IsExcSeq fun a : Fin m => (⟨X (Fin.castSucc a), 0⟩ : SRep k B0) :=
      ⟨fun a => hX.1 _, fun a b hab => hX.2 _ _ (Fin.castSucc_lt_castSucc_iff.2 hab)⟩
    have hsub : ∀ N, W N ∧ rperp E N → wideSpan X N := fun N hN =>
      WideGen.mono (fun Z hZ => hZ.elim Or.inl fun ⟨a, e⟩ => Or.inr ⟨Fin.castSucc a, e⟩)
        (ih hW' hG' hsat' hrk' hX' hXe N hN)
    exact WideGen.le (isWide_wideSpan X)
      (fun Z hZ => hZ.elim (fun e => e ▸ mem_wideSpan X (Fin.last m)) (hsub Z))
      (hW.wideGen_refl hEW hE hM)

end QuiverMutation.ST
