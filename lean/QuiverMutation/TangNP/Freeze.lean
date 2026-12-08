import QuiverMutation.Tang.Unfreeze

/-!
# Prop 7.1 with permuted frozen indices (Tang §7, as used in §9)

Tang (hexagon:2611.00163), Proposition `prop:freeze`: "Suppose every successful ordinary endpoint
permutation of the enlarged matrices preserves the sets of old active and old frozen indices. Then any
ordinary equivalence gives an equivalence on the old matrices by mutating only old active indices, with
the induced permutation on the old sets."

`Tang.unfreeze_forward` (Track Q) proves this when the permutation fixes every old frozen index (the
case of §8). Tang §9 applies the proposition with the data vertices frozen, and the endpoint
permutation may permute the data rows. `unfreeze_forward_perm` is the general statement; the proof is
that of `Tang.unfreeze_forward` with the endpoint step adapted (the kernel column vanishes at every old
frozen index of the target, so at every preimage).
-/

namespace TangNP

open QuiverMutation Matrix Tang

variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]

/-- **Tang Prop 7.1** (forward direction) for endpoint permutations preserving the old active and old
frozen sets. -/
theorem unfreeze_forward_perm {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} {G : β → ℤ} (hB : GIsSkew B)
    (hev : ∀ x y, Even (B x y)) (hG : ∀ f, 2 ≤ G f) (hGe : ∀ f, Even (G f))
    {ks : List ((α ⊕ β) ⊕ Tri β)} {π : Equiv.Perm ((α ⊕ β) ⊕ Tri β)}
    (h : gmutateSeq ks (attach B G) = grelabel π (attach B' G))
    (hold : ∀ x, ∃ y, π (Sum.inl x) = Sum.inl y)
    (hfr : ∀ f, ∃ f', π (Sum.inl (Sum.inr f)) = Sum.inl (Sum.inr f')) :
    ∃ (ks' : List α) (τ : Equiv.Perm (α ⊕ β)),
      gmutateSeq (ks'.map Sum.inl) B = grelabel τ B' ∧ ∀ x, π (Sum.inl x) = Sum.inl (τ x) := by
  set s₀ : St ((α ⊕ β) ⊕ Tri β) := ⟨attach B G, vTri⟩ with hs₀
  have hgood₀ : Good (fun _ => True) s₀ := good_attach hB hev hGe
  obtain ⟨ks', hp, hrun⟩ := normalize hgood₀ vTri_nonneg (fun k _ => inc_attach B hG k) ks
    (fun _ _ => trivial)
  have hendB : (s₀.run ks').B = grelabel π (attach B' G) := by rw [hrun, St.run_B]; exact h
  -- old frozen coordinates vanish at the endpoint (at every preimage of an old frozen index)
  have hend : ∀ f, (s₀.run ks').v (Sum.inl (Sum.inr f)) = 0 := by
    intro f
    have hker : ∀ z, (grelabel π (attach B' G) *ᵥ (s₀.run ks').v) z = 0 := by
      intro z; rw [← hendB]; exact (hgood₀.run hp.active).ker z trivial
    have hker' : ∀ z, (attach B' G *ᵥ ((s₀.run ks').v ∘ π.symm)) z = 0 := by
      intro z
      have := hker (π.symm z)
      rwa [mulVec_grelabel, Equiv.apply_symm_apply] at this
    obtain ⟨f', hf'⟩ := hfr f
    have := zero_of_ker_attach hG hker' f'
    have hπ : π.symm (Sum.inl (Sum.inr f')) = Sum.inl (Sum.inr f) := by
      rw [Equiv.symm_apply_eq, hf']
    simpa [hπ] using this
  -- hence along the whole path
  have hzero : ∀ ks₁ ks₂, ks' = ks₁ ++ ks₂ → ∀ f, (s₀.run ks₁).v (Sum.inl (Sum.inr f)) = 0 := by
    intro ks₁ ks₂ he f
    rw [he] at hp hend
    have h1 := (hp.v_le (Sum.inl (Sum.inr f))).1
    have h2 := (hp.v_le (Sum.inl (Sum.inr f))).2
    have h0 : s₀.v (Sum.inl (Sum.inr f)) = 0 := rfl
    rw [hend f] at h2
    omega
  -- triangle invariants along prefixes without old frozen letters
  have hinv : ∀ ks₁ ks₂, ks' = ks₁ ++ ks₂ → (∀ z ∈ ks₁, ¬ IsOF z) → TriInv G (s₀.run ks₁) := by
    intro ks₁
    induction ks₁ using List.reverseRecOn with
    | nil => intro _ _ _; exact triInv_attach hB G
    | append_singleton l z ih =>
      intro ks₂ he hno
      have he' : ks' = l ++ (z :: ks₂) := by rw [he]; simp
      have hl := ih (z :: ks₂) he' (fun y hy => hno y (by simp [hy]))
      rw [St.run_concat]
      exact hl.mut (hgood₀.run (fun _ _ => trivial)) (hzero l (z :: ks₂) he')
        (hno z (by simp))
  -- no letter is an old frozen index
  have hnofr : ∀ z ∈ ks', ¬ IsOF z := by
    by_contra hcon
    push Not at hcon
    obtain ⟨pre, z, post, he, ⟨f, rfl⟩, hpre⟩ := exists_first IsOF ks' hcon
    have hT := hinv pre (Sum.inl (Sum.inr f) :: post) he hpre
    set σ := s₀.run pre
    have hnn : ∀ i, 0 ≤ σ.v i := by
      rw [he, NonDecPath.append_iff] at hp
      exact hp.1.nonneg vTri_nonneg
    have hvf' : (σ.mut (Sum.inl (Sum.inr f))).v (Sum.inl (Sum.inr f)) = 0 := by
      have := hzero (pre ++ [Sum.inl (Sum.inr f)]) post (by rw [he]; simp) f
      rwa [St.run_concat] at this
    have hvf : σ.v (Sum.inl (Sum.inr f)) = 0 := hzero pre _ he f
    have hbud : G f ≤ budget σ.B σ.v (Sum.inl (Sum.inr f)) := by
      rw [← hT.charge f]
      calc ∑ j ∈ triSet f, σ.B (Sum.inl (Sum.inr f)) j * σ.v j
          ≤ ∑ j ∈ triSet f, pos (σ.B (Sum.inl (Sum.inr f)) j) * σ.v j :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (hnn j)
        _ ≤ budget σ.B σ.v (Sum.inl (Sum.inr f)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun j _ _ => mul_nonneg (pos_nonneg _) (hnn j))
    rw [St.mut_v_self, hvf] at hvf'
    have := hG f
    omega
  -- the old block
  have hold' := oldBlock_gmutateSeq ks' (triShape_attach hB G) hnofr
  have hoB : oldBlock (attach B G) = B := rfl
  rw [hoB] at hold'
  have hsame : gmutateSeq ks' (attach B G) = grelabel π (attach B' G) := by
    have := St.run_B ks' s₀
    rw [hendB] at this
    exact this.symm
  rw [hsame] at hold'
  -- restrict the relabelling to the old indices
  choose τf hτf using hold
  have hτinj : Function.Injective τf := by
    intro x x' he
    have : π (Sum.inl x) = π (Sum.inl x') := by rw [hτf, hτf, he]
    simpa using π.injective this
  set τ := Equiv.ofBijective τf (Finite.injective_iff_bijective.1 hτinj) with hτ
  have hτa : ∀ x, π (Sum.inl x) = Sum.inl (τ x) := hτf
  refine ⟨ks'.filterMap oldA, τ, ?_, hτa⟩
  rw [← hold']
  ext x y
  simp only [oldBlock, grelabel_apply, hτa, attach_old_old]

end TangNP
