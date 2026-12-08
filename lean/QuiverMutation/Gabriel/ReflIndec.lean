import QuiverMutation.Gabriel.ReflIso

/-!
# Reflection functors and indecomposable representations (GAB, part 1)

[BGP, §1, Thm 1.1(1)–(3)]. For `IsSinkRefl v B R`:
* `hIn_surjective_of_indec`: an indecomposable `V` other than the simple `S(v)` has `hIn` onto
  (so `V` has no summand `S(v)`); dually `hOut_injective_of_indec` at the source `v` of `R`;
* `Sp_isIndec`, `Sm_isIndec`: `F_v^±` send such indecomposables to indecomposables;
* `stepPlus`, `stepMinus`: an indecomposable `V ≇ S(v)` has `F_v^+ V` indecomposable with dimension vector
  `s_v (dim V)` and `F_v^- F_v^+ V ≅ V` (and dually);
* `dimv_Sp_ne_simple`: `F_v^+ V` is never the simple at `v`.
-/

namespace QuiverMutation.Gabriel

open Module ST

variable {n : ℕ} {k : Type} [Field k]

/-! ### Linear algebra -/

/-- A space whose only idempotent endomorphisms are `0` and `1` has dimension at most `1`. -/
lemma finrank_le_one_of_idem (M : Type) [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    (h : ∀ π : M →ₗ[k] M, π ∘ₗ π = π → π = 0 ∨ π = LinearMap.id) : finrank k M ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have : Nontrivial M := Module.nontrivial_of_finrank_pos (R := k) (M := M) (by omega)
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  obtain ⟨C, hC⟩ := (k ∙ x).exists_isCompl
  let π := Submodule.IsCompl.projection hC
  have hidem : π ∘ₗ π = π := LinearMap.ext fun y =>
    Submodule.IsCompl.projection_apply_left hC ⟨π y, Submodule.IsCompl.projection_apply_mem hC y⟩
  have hπx : π x = x :=
    Submodule.IsCompl.projection_apply_left hC ⟨x, Submodule.mem_span_singleton_self x⟩
  rcases h π hidem with h0 | h1
  · exact hx (by rw [← hπx, h0, LinearMap.zero_apply])
  · have hCbot : C = ⊥ := by
      rw [eq_bot_iff]
      intro c hc
      have : π c = 0 := (Submodule.IsCompl.projection_apply_eq_zero_iff hC).2 hc
      rw [h1, LinearMap.id_apply] at this
      rw [this]; exact Submodule.zero_mem _
    have htop : (k ∙ x) = ⊤ := by
      have := hC.sup_eq_top
      rwa [hCbot, sup_bot_eq] at this
    have := finrank_span_singleton (K := k) hx
    rw [htop, finrank_top] at this
    omega

section Concentrated

variable {B0 : Mat n}

/-- An indecomposable representation concentrated at a vertex `v` without loops is the simple `S(v)`
(dimension vector `e_v`). -/
theorem dimv_eq_simple_of_concentrated {V : Rep k B0} (hV : IsIndec V) {v : Fin n}
    (hloop : (B0 v v).toNat = 0) (h0 : ∀ j, j ≠ v → ∀ x : V.V j, x = 0) : V.dimv = simple v := by
  have hle : finrank k (V.V v) ≤ 1 := by
    refine finrank_le_one_of_idem _ fun π hπ => ?_
    let e : HomSp V V := HomSp.mk' (Pi.single (M := fun j => V.V j →ₗ[k] V.V j) v π)
      fun i j a x => by
        by_cases hi : i = v
        · by_cases hj : j = v
          · subst hi; subst hj; exact (Fin.cast hloop a).elim0
          · exact (h0 j hj _).trans (h0 j hj _).symm
        · rw [h0 i hi x, map_zero, map_zero, map_zero]
    have he : HomSp.comp e e = e := HomSp.ext' fun j x => by
      by_cases hj : j = v
      · subst hj
        simp only [e, HomSp.comp_apply, LinearMap.comp_apply, HomSp.mk'_apply, Pi.single_eq_same]
        exact LinearMap.congr_fun hπ x
      · exact (h0 j hj _).trans (h0 j hj _).symm
    rcases hV.idem e he with h' | h'
    · left
      ext x
      have := congrArg (fun f : HomSp V V => f.1 v x) h'
      simpa [e] using this
    · right
      ext x
      have := congrArg (fun f : HomSp V V => f.1 v x) h'
      simpa [e] using this
  have hpos : finrank k (V.V v) ≠ 0 := by
    intro hz
    apply hV.1
    funext j
    by_cases hj : j = v
    · subst hj; simp [Rep.dimv, hz]
    · have : Subsingleton (V.V j) := ⟨fun a b => (h0 j hj a).trans (h0 j hj b).symm⟩
      simp [Rep.dimv]
  funext j
  by_cases hj : j = v
  · subst hj
    simp only [Rep.dimv, simple, Pi.single_eq_same]
    omega
  · have : Subsingleton (V.V j) := ⟨fun a b => (h0 j hj a).trans (h0 j hj b).symm⟩
    simp [Rep.dimv, simple, Pi.single_eq_of_ne hj]

end Concentrated

variable {B R : Mat n} {v : Fin n} (hr : IsSinkRefl v B R)

/-! ### No simple summand at `v` -/

include hr in
/-- **[BGP, Thm 1.1(1)]**: an indecomposable representation `V ≇ S(v)` at a sink `v` has `hIn` onto. -/
theorem hIn_surjective_of_indec {V : Rep k B} (hV : IsIndec V) (hd : V.dimv ≠ simple v) :
    Function.Surjective (hIn v V) := by
  rw [← LinearMap.range_eq_top]
  obtain ⟨C, hC⟩ := (LinearMap.range (hIn v V)).exists_isCompl
  let π := Submodule.IsCompl.projection hC.symm
  have hπU : ∀ u ∈ LinearMap.range (hIn v V), π u = 0 := fun u hu =>
    (Submodule.IsCompl.projection_apply_eq_zero_iff hC.symm).2 hu
  have hπC : ∀ c ∈ C, π c = c := fun c hc =>
    Submodule.IsCompl.projection_apply_left hC.symm ⟨c, hc⟩
  let e : HomSp V V := HomSp.mk' (Pi.single (M := fun j => V.V j →ₗ[k] V.V j) v π)
    fun i j a x => by
      by_cases hi : i = v
      · subst hi; exact (B_out_elim hr a).elim
      by_cases hj : j = v
      · subst hj
        rw [Pi.single_eq_of_ne hi, LinearMap.zero_apply, map_zero, Pi.single_eq_same]
        refine (hπU _ ?_).symm
        rw [← hIn_single (q := ⟨i, a⟩)]
        exact LinearMap.mem_range_self _ _
      · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj, LinearMap.zero_apply, map_zero,
          LinearMap.zero_apply]
  have he : HomSp.comp e e = e := HomSp.ext' fun j x => by
    by_cases hj : j = v
    · subst hj
      simp only [e, HomSp.comp_apply, LinearMap.comp_apply, HomSp.mk'_apply, Pi.single_eq_same]
      exact hπC _ (Submodule.IsCompl.projection_apply_mem hC.symm x)
    · simp [e, Pi.single_eq_of_ne hj]
  rcases hV.idem e he with h' | h'
  · have hC0 : C = ⊥ := by
      rw [eq_bot_iff]
      intro c hc
      have := congrArg (fun f : HomSp V V => f.1 v c) h'
      simp only [e, HomSp.mk'_apply, Pi.single_eq_same, HomSp.zero_apply] at this
      rw [hπC c hc] at this
      rw [this]; exact Submodule.zero_mem _
    have := hC.sup_eq_top
    rwa [hC0, sup_bot_eq] at this
  · exfalso
    apply hd
    refine dimv_eq_simple_of_concentrated hV (hr.sinkB v) fun j hj x => ?_
    have := congrArg (fun f : HomSp V V => f.1 j x) h'
    simpa [e, Pi.single_eq_of_ne hj] using this.symm

include hr in
/-- **[BGP, Thm 1.1(1')]**: an indecomposable `W ≇ S(v)` at the source `v` of `R` has `hOut` injective. -/
theorem hOut_injective_of_indec {W : Rep k R} (hW : IsIndec W) (hd : W.dimv ≠ simple v) :
    Function.Injective (hOut v W) := by
  rw [← LinearMap.ker_eq_bot]
  obtain ⟨C, hC⟩ := (LinearMap.ker (hOut v W)).exists_isCompl
  let π := Submodule.IsCompl.projection hC
  have hπK : ∀ w, hOut v W (π w) = 0 := fun w => Submodule.IsCompl.projection_apply_mem hC w
  have hπK' : ∀ u ∈ LinearMap.ker (hOut v W), π u = u := fun u hu =>
    Submodule.IsCompl.projection_apply_left hC ⟨u, hu⟩
  let e : HomSp W W := HomSp.mk' (Pi.single (M := fun j => W.V j →ₗ[k] W.V j) v π)
    fun i j a x => by
      by_cases hj : j = v
      · subst hj; exact (R_in_elim hr a).elim
      by_cases hi : i = v
      · subst hi
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hj, LinearMap.zero_apply]
        exact congrFun (hπK x) ⟨j, a⟩
      · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj, LinearMap.zero_apply, map_zero,
          LinearMap.zero_apply]
  have he : HomSp.comp e e = e := HomSp.ext' fun j x => by
    by_cases hj : j = v
    · subst hj
      simp only [e, HomSp.comp_apply, LinearMap.comp_apply, HomSp.mk'_apply, Pi.single_eq_same]
      exact hπK' _ (hπK x)
    · simp [e, Pi.single_eq_of_ne hj]
  rcases hW.idem e he with h' | h'
  · rw [eq_bot_iff]
    intro u hu
    have := congrArg (fun f : HomSp W W => f.1 v u) h'
    simp only [e, HomSp.mk'_apply, Pi.single_eq_same, HomSp.zero_apply] at this
    rw [hπK' u hu] at this
    rw [this]; exact Submodule.zero_mem _
  · exfalso
    apply hd
    refine dimv_eq_simple_of_concentrated hW (hr.srcR v) fun j hj x => ?_
    have := congrArg (fun f : HomSp W W => f.1 j x) h'
    simpa [e, Pi.single_eq_of_ne hj] using this.symm

/-! ### Faithfulness -/

lemma Sm.map_inj {W W' : Rep k R} (hi : Function.Injective (hOut v W')) {g1 g2 : HomSp W W'}
    (h : Sm.map hr g1 = Sm.map hr g2) : g1 = g2 := by
  have hne : ∀ j, j ≠ v → ∀ x, g1.1 j x = g2.1 j x := fun j hj x => by
    have := congrArg (fun f : HomSp (Sm hr W) (Sm hr W') => f.1 j (Submodule.Quotient.mk (x, 0))) h
    change Submodule.Quotient.mk (g1.1 j x, outSpMap g1 0) =
      Submodule.Quotient.mk (g2.1 j x, outSpMap g2 0) at this
    rw [Submodule.Quotient.eq, mem_smSub_ne _ hj] at this
    exact sub_eq_zero.1 this
  refine HomSp.ext' fun j x => ?_
  by_cases hj : j = v
  · subst hj
    apply hi
    rw [hOut_comp, hOut_comp]
    funext r
    simp only [outSpMap_apply]
    exact hne r.1 (OutArr.ne hr r) _
  · exact hne j hj x

lemma Sp.map_inj {V V' : Rep k B} (hs : Function.Surjective (hIn v V)) {f1 f2 : HomSp V V'}
    (h : Sp.map hr f1 = Sp.map hr f2) : f1 = f2 := by
  have hne : ∀ j, j ≠ v → ∀ x, f1.1 j x = f2.1 j x := fun j hj x => by
    have := congrArg (fun f : HomSp (Sp hr V) (Sp hr V') =>
      (f.1 j ⟨(x, 0), (mem_spSub_ne V hj _).2 rfl⟩).1.1) h
    simpa using this
  refine HomSp.ext' fun j x => ?_
  by_cases hj : j = v
  · subst hj
    obtain ⟨e, rfl⟩ := hs x
    rw [← hIn_inSpMap, ← hIn_inSpMap]
    congr 1
    funext q
    exact hne q.1 (InArr.ne hr q) _
  · exact hne j hj x

/-! ### Indecomposables -/

lemma isZero_Sm_of {W : Rep k R} (hi : Function.Injective (hOut v W)) (h : W.IsZero) :
    (Sm hr W).IsZero := by
  unfold Rep.IsZero at h ⊢
  rw [dimv_Sm hr W hi, h]
  funext j
  by_cases hj : j = v
  · subst hj; simp [reflVec_self]
  · rw [reflVec_ne B hj]

lemma isZero_Sp_of {V : Rep k B} (hs : Function.Surjective (hIn v V)) (h : V.IsZero) :
    (Sp hr V).IsZero := by
  unfold Rep.IsZero at h ⊢
  rw [dimv_Sp hr V hs, h]
  funext j
  by_cases hj : j = v
  · subst hj; simp [reflVec_self]
  · rw [reflVec_ne B hj]

/-- **[BGP, Thm 1.1(3)]**: `F_v^+` sends an indecomposable with `hIn` onto to an indecomposable. -/
theorem Sp_isIndec {V : Rep k B} (hV : IsIndec V) (hs : Function.Surjective (hIn v V)) :
    IsIndec (Sp hr V) := by
  have hI : IsIndec (Sm hr (Sp hr V)) := hV.of_iso (smspIso hr V hs).symm
  refine isIndec_of_idem (fun h0 => hV.1 ?_) fun ε hε => ?_
  · have := isZero_Sm_of hr (hOut_Sp_injective hr V) h0
    unfold Rep.IsZero at this ⊢
    rw [← (smspIso hr V hs).dimv_eq, this]
  · have hε' : HomSp.comp (Sm.map hr ε) (Sm.map hr ε) = Sm.map hr ε := by
      rw [← Sm.map_comp, hε]
    rcases hI.idem _ hε' with h' | h'
    · left
      exact Sm.map_inj hr (hOut_Sp_injective hr V) (h'.trans (Sm.map_zero hr).symm)
    · right
      exact Sm.map_inj hr (hOut_Sp_injective hr V) (h'.trans (Sm.map_id hr).symm)

/-- **[BGP, Thm 1.1(3')]**: `F_v^-` sends an indecomposable with `hOut` injective to an
indecomposable. -/
theorem Sm_isIndec {W : Rep k R} (hW : IsIndec W) (hi : Function.Injective (hOut v W)) :
    IsIndec (Sm hr W) := by
  have hI : IsIndec (Sp hr (Sm hr W)) := hW.of_iso (spsmIso hr W hi)
  refine isIndec_of_idem (fun h0 => hW.1 ?_) fun ε hε => ?_
  · have := isZero_Sp_of hr (hIn_Sm_surjective hr W) h0
    unfold Rep.IsZero at this ⊢
    rw [(spsmIso hr W hi).dimv_eq, this]
  · have hε' : HomSp.comp (Sp.map hr ε) (Sp.map hr ε) = Sp.map hr ε := by
      rw [← Sp.map_comp, hε]
    rcases hI.idem _ hε' with h' | h'
    · left
      exact Sp.map_inj hr (hIn_Sm_surjective hr W) (h'.trans (Sp.map_zero hr).symm)
    · right
      exact Sp.map_inj hr (hIn_Sm_surjective hr W) (h'.trans (Sp.map_id hr).symm)

/-- `F_v^+ V` is never the simple representation at `v` (its `hOut` is injective into a space supported
away from `v`). -/
theorem dimv_Sp_ne_simple (V : Rep k B) : (Sp hr V).dimv ≠ simple v := by
  intro hd
  have h0 : ∀ r : OutArr R v, finrank k ((Sp hr V).V r.1) = 0 := fun r => by
    have := congrFun hd r.1
    simp only [Rep.dimv, simple, Pi.single_eq_of_ne (OutArr.ne hr r), Nat.cast_eq_zero] at this
    exact this
  have h1 : finrank k ((Sp hr V).V v) = 1 := by
    have := congrFun hd v
    simp only [Rep.dimv, simple, Pi.single_eq_same, Nat.cast_eq_one] at this
    exact this
  have hle := LinearMap.finrank_le_finrank_of_injective (hOut_Sp_injective hr V)
  rw [h1, Module.finrank_pi_fintype] at hle
  simp [h0] at hle

/-! ### One reflection step on indecomposables -/

/-- **One step of the forward process**: an indecomposable `V ≇ S(v)` at the sink `v` gives an
indecomposable `F_v^+ V` with dimension vector `s_v (dim V)`, and `F_v^- F_v^+ V ≅ V`. -/
theorem stepPlus {V : Rep k B} (hV : IsIndec V) (hd : V.dimv ≠ simple v) :
    IsIndec (Sp hr V) ∧ (Sp hr V).dimv = reflVec B v V.dimv ∧
      Nonempty (RepIso (Sm hr (Sp hr V)) V) :=
  have hs := hIn_surjective_of_indec hr hV hd
  ⟨Sp_isIndec hr hV hs, dimv_Sp hr V hs, ⟨smspIso hr V hs⟩⟩

/-- **One step of the backward process**: an indecomposable `W ≇ S(v)` at the source `v` gives an
indecomposable `F_v^- W` with dimension vector `s_v (dim W)`, and `W ≅ F_v^+ F_v^- W`. -/
theorem stepMinus {W : Rep k R} (hW : IsIndec W) (hd : W.dimv ≠ simple v) :
    IsIndec (Sm hr W) ∧ (Sm hr W).dimv = reflVec B v W.dimv ∧
      Nonempty (RepIso W (Sp hr (Sm hr W))) :=
  have hi := hOut_injective_of_indec hr hW hd
  ⟨Sm_isIndec hr hW hi, dimv_Sm hr W hi, ⟨spsmIso hr W hi⟩⟩

end QuiverMutation.Gabriel
