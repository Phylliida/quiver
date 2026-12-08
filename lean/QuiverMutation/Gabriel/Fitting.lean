import QuiverMutation.Gabriel.ReflIso

/-!
# Fitting's lemma for representations; endomorphism rings of indecomposables are local (GAB, S1a)

[Fitting 1933]; see Crawley-Boevey, *Lectures on representations of quivers*, §2 (Fitting's lemma).

* `fitting`: an endomorphism `e` of an indecomposable representation is nilpotent or an isomorphism
  (`V = ker eᴺ ⊕ im eᴺ` as representations for large `N`; the projection onto `im eᴺ` is an idempotent
  endomorphism);
* `IsIndec.add_eq_id`: if `f + g = 1` in `End V` then `f` or `g` is invertible (`End V` is local);
* `IsIndec.exists_isInv_of_sum_eq_id`: if `Σ_t f_t = 1` then some `f_t` is invertible.
-/

namespace QuiverMutation.Gabriel

open Module ST

variable {n : ℕ} {k : Type} [Field k] {B0 : Mat n}

/-- `eᴺ`. -/
def HomSp.npow {V : Rep k B0} (e : HomSp V V) : ℕ → HomSp V V
  | 0 => HomSp.id V
  | N + 1 => HomSp.comp e (HomSp.npow e N)

lemma HomSp.npow_apply {V : Rep k B0} (e : HomSp V V) (N : ℕ) (i : Fin n) :
    (HomSp.npow e N).1 i = (e.1 i) ^ N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    change e.1 i ∘ₗ (HomSp.npow e N).1 i = _
    rw [ih, pow_succ']; rfl

/-- An endomorphism invertible at every vertex. -/
def HomSp.IsInv {V : Rep k B0} (e : HomSp V V) : Prop := ∀ i, Function.Bijective (e.1 i)

/-- **Fitting's lemma**: an endomorphism of an indecomposable representation is nilpotent or an
isomorphism. -/
theorem fitting {V : Rep k B0} (hV : IsIndec V) (e : HomSp V V) : (∃ N, HomSp.npow e N = 0) ∨ HomSp.IsInv e := by
  have hev : ∀ᶠ N in Filter.atTop, ∀ i, IsCompl (LinearMap.ker ((e.1 i) ^ N)) (LinearMap.range ((e.1 i) ^ N)) :=
    Filter.eventually_all.2 fun i => LinearMap.eventually_isCompl_ker_pow_range_pow (e.1 i)
  obtain ⟨N, hN⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨hc, hN1⟩ := hN
  -- arrows preserve kernels and images of `eᴺ`
  have hcomm : ∀ i j (a : Fin (B0 i j).toNat) (x : V.V i),
      V.arr i j a ((e.1 i ^ N) x) = (e.1 j ^ N) (V.arr i j a x) := fun i j a x => by
    rw [← HomSp.npow_apply, ← HomSp.npow_apply]; exact HomSp.comm _ i j a x
  let P : ∀ i, V.V i →ₗ[k] V.V i := fun i => Submodule.IsCompl.projection (hc i).symm
  have hPr : ∀ i, ∀ y ∈ LinearMap.range ((e.1 i) ^ N), P i y = y := fun i y hy =>
    Submodule.IsCompl.projection_apply_left (hc i).symm ⟨y, hy⟩
  have hPk : ∀ i, ∀ y ∈ LinearMap.ker ((e.1 i) ^ N), P i y = 0 := fun i y hy =>
    (Submodule.IsCompl.projection_apply_eq_zero_iff (hc i).symm).2 hy
  have hPmem : ∀ i x, P i x ∈ LinearMap.range ((e.1 i) ^ N) := fun i x =>
    Submodule.IsCompl.projection_apply_mem (hc i).symm x
  have hdec : ∀ i (x : V.V i), ∃ y ∈ LinearMap.ker ((e.1 i) ^ N), ∃ z ∈ LinearMap.range ((e.1 i) ^ N),
      x = y + z := fun i x => by
    have := (hc i).sup_eq_top
    have hx : x ∈ LinearMap.ker ((e.1 i) ^ N) ⊔ LinearMap.range ((e.1 i) ^ N) := by rw [this]; trivial
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    exact ⟨y, hy, z, hz, rfl⟩
  let p : HomSp V V := HomSp.mk' P fun i j a x => by
    obtain ⟨y, hy, z, hz, rfl⟩ := hdec i x
    have hy' : V.arr i j a y ∈ LinearMap.ker ((e.1 j) ^ N) := by
      rw [LinearMap.mem_ker, ← hcomm, LinearMap.mem_ker.1 hy, map_zero]
    have hz' : V.arr i j a z ∈ LinearMap.range ((e.1 j) ^ N) := by
      obtain ⟨w, rfl⟩ := hz; exact ⟨V.arr i j a w, (hcomm i j a w).symm⟩
    rw [map_add (P i), hPk i y hy, hPr i z hz, zero_add, map_add (V.arr i j a), map_add (P j),
      hPk j _ hy', hPr j _ hz', zero_add]
  have hp : HomSp.comp p p = p := HomSp.ext' fun i x => hPr i _ (hPmem i x)
  rcases hV.idem p hp with h0 | h1
  · left
    refine ⟨N, HomSp.ext' fun i x => ?_⟩
    have := congrArg (fun f : HomSp V V => f.1 i ((e.1 i ^ N) x)) h0
    simp only [p, HomSp.mk'_apply, HomSp.zero_apply] at this
    rw [hPr i _ (LinearMap.mem_range_self _ x)] at this
    rw [HomSp.npow_apply]; exact this
  · right
    unfold HomSp.IsInv
    intro i
    have hinj : Function.Injective ((e.1 i) ^ N) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro y hy
      have := congrArg (fun f : HomSp V V => f.1 i y) h1
      simp only [p, HomSp.mk'_apply, HomSp.id_apply, LinearMap.id_apply] at this
      rw [hPk i y hy] at this
      rw [← this]; exact Submodule.zero_mem _
    have hinj1 : Function.Injective (e.1 i) := by
      intro a b hab
      apply hinj
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, hab]
    exact ⟨hinj1, LinearMap.injective_iff_surjective.1 hinj1⟩

/-! ### Locality -/

/-- The inverse of an endomorphism invertible at every vertex. -/
noncomputable def HomSp.inv {V : Rep k B0} {e : HomSp V V} (he : HomSp.IsInv e) : HomSp V V :=
  (RepIso.ofBij e he).symm.hom

lemma HomSp.inv_comp {V : Rep k B0} {e : HomSp V V} (he : HomSp.IsInv e) : HomSp.comp (HomSp.inv he) e = HomSp.id V :=
  HomSp.ext' fun i x => by
    simp [HomSp.inv, RepIso.hom_apply, RepIso.symm_e_apply]
    exact (LinearEquiv.ofBijective (e.1 i) (he i)).symm_apply_apply x

lemma HomSp.comp_inv {V : Rep k B0} {e : HomSp V V} (he : HomSp.IsInv e) : HomSp.comp e (HomSp.inv he) = HomSp.id V :=
  HomSp.ext' fun i x => by
    simp [HomSp.inv, RepIso.hom_apply, RepIso.symm_e_apply]
    exact (LinearEquiv.ofBijective (e.1 i) (he i)).apply_symm_apply x

lemma HomSp.isInv_inv {V : Rep k B0} {e : HomSp V V} (he : HomSp.IsInv e) : HomSp.IsInv (HomSp.inv he) :=
  fun i => ((RepIso.ofBij e he).symm.e i).bijective

lemma HomSp.isInv_comp {V : Rep k B0} {e f : HomSp V V} (he : HomSp.IsInv e) (hf : HomSp.IsInv f) :
    HomSp.IsInv (HomSp.comp e f) := fun i => (he i).comp (hf i)

lemma HomSp.isInv_of_comp_left {V : Rep k B0} {e f : HomSp V V} (he : HomSp.IsInv e)
    (hef : HomSp.IsInv (HomSp.comp e f)) : HomSp.IsInv f := by
  have : f = HomSp.comp (HomSp.inv he) (HomSp.comp e f) := by
    rw [← HomSp.comp_assoc, HomSp.inv_comp, HomSp.id_comp]
  rw [this]
  exact HomSp.isInv_comp (HomSp.isInv_inv he) hef

/-- **`End V` is local** for indecomposable `V`: if `f + g = 1`, one of them is invertible. -/
theorem IsIndec.add_eq_id {V : Rep k B0} (hV : IsIndec V) {f g : HomSp V V} (h : f + g = HomSp.id V) :
    HomSp.IsInv f ∨ HomSp.IsInv g := by
  rcases fitting hV f with ⟨N, hN⟩ | hf
  · right
    unfold HomSp.IsInv
    intro i
    have hnil : IsNilpotent (f.1 i : Module.End k (V.V i)) := ⟨N, by
      have := congrArg (fun F : HomSp V V => F.1 i) hN
      simpa [HomSp.npow_apply] using this⟩
    have hu := hnil.isUnit_one_sub
    have hg : g.1 i = 1 - f.1 i := by
      ext x
      have h' := congrArg (fun F : HomSp V V => F.1 i x) h
      simp only [HomSp.add_apply', HomSp.id_apply, LinearMap.id_apply] at h'
      simp only [LinearMap.sub_apply, Module.End.one_apply]
      exact eq_sub_of_add_eq' h'
    rw [hg]
    exact (Module.End.isUnit_iff _).1 hu
  · exact Or.inl hf

/-- If `Σ_t f_t = 1` in `End V` (`V` indecomposable) then some `f_t` is invertible. -/
theorem IsIndec.exists_isInv_of_sum_eq_id {V : Rep k B0} (hV : IsIndec V) {ι : Type*} (s : Finset ι)
    (f : ι → HomSp V V) (h : ∑ t ∈ s, f t = HomSp.id V) : ∃ t ∈ s, HomSp.IsInv (f t) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    exfalso
    apply hV.1
    rw [Finset.sum_empty] at h
    refine (Rep.isZero_iff V).2 fun i => ⟨fun a b => ?_⟩
    have ha := congrArg (fun F : HomSp V V => F.1 i a) h
    have hb := congrArg (fun F : HomSp V V => F.1 i b) h
    simp only [HomSp.zero_apply, HomSp.id_apply, LinearMap.id_apply] at ha hb
    rw [← ha, ← hb]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at h
    rcases hV.add_eq_id h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · -- `Σ_s f = u` invertible: `Σ_s u⁻¹ f = 1`
      set u := ∑ t ∈ s, f t
      obtain ⟨t, hts, ht⟩ := ih (fun t => HomSp.comp (HomSp.inv h2) (f t)) (by
        rw [← HomSp.comp_sum, HomSp.inv_comp])
      exact ⟨t, Finset.mem_insert_of_mem hts, HomSp.isInv_of_comp_left (HomSp.isInv_inv h2) ht⟩

end QuiverMutation.Gabriel
