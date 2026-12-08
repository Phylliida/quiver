import QuiverMutation.BBH.Components

/-!
# Beineke–Brüstle–Hille, Theorem 4.2 b): `Γ̄` respects the connected components of `V(C)_smooth`

A. Beineke, T. Brüstle, L. Hille, *Cluster-cyclic quivers with three vertices and the Markov
equation*, Algebr. Represent. Theory 14 (2011) (arXiv:math/0612213), Thm 4.2 b).

**`bbh_thm_4_2b`**: every generator `g` of `Γ̄` (the mutations `μ₁, μ₂, μ₃` and the transpositions)
maps `V(C)_smooth` onto itself and maps the connected component of `p` onto the connected component of
`g(p)`; hence `Γ̄` permutes the connected components of `V(C)_smooth` (and of `V(C)`).
-/

namespace QuiverMutation.BBH

open Set

/-- The generators of `Γ̄` as maps. -/
def genMap : Fin 5 → R3 → R3
  | 0 => rmu 0
  | 1 => rmu 1
  | 2 => rmu 2
  | 3 => rsw12
  | 4 => rsw23

lemma genMap_rgen (i : Fin 5) (t : R3) : RGen t (genMap i t) := by
  fin_cases i
  · exact RGen.muStep 0 t
  · exact RGen.muStep 1 t
  · exact RGen.muStep 2 t
  · exact RGen.s12 t
  · exact RGen.s23 t

lemma genMap_invol (i : Fin 5) (t : R3) : genMap i (genMap i t) = t := by
  fin_cases i <;> simp [genMap]

lemma continuous_genMap (i : Fin 5) : Continuous (genMap i) := by
  fin_cases i
  · exact continuous_rmu 0
  · exact continuous_rmu 1
  · exact continuous_rmu 2
  · exact continuous_rsw12
  · exact continuous_rsw23

lemma genMap_singSet (i : Fin 5) {t : R3} (ht : t ∈ singSet) : genMap i t ∈ singSet := by
  simp only [singSet, mem_insert_iff, mem_singleton_iff] at ht ⊢
  fin_cases i <;> rcases ht with rfl | rfl | rfl | rfl <;> norm_num [genMap]

lemma genMap_VC (i : Fin 5) {C : ℝ} {t : R3} (ht : t ∈ VC C) : genMap i t ∈ VC C :=
  (genMap_rgen i t).mem_VC ht

lemma genMap_VCs (i : Fin 5) {C : ℝ} {t : R3} (ht : t ∈ VCs C) : genMap i t ∈ VCs C := by
  refine ⟨genMap_VC i ht.1, fun hs => ht.2 ?_⟩
  have := genMap_singSet i hs
  rwa [genMap_invol] at this

/-- An involutive continuous self-map of `S` maps connected components of `S` onto connected
components. -/
lemma image_connectedComponentIn_invol {S : Set R3} {g : R3 → R3} (hc : Continuous g)
    (hinv : ∀ t, g (g t) = t) (hS : ∀ t ∈ S, g t ∈ S) {p : R3} (hp : p ∈ S) :
    g '' connectedComponentIn S p = connectedComponentIn S (g p) := by
  have sub : ∀ q ∈ S, g '' connectedComponentIn S q ⊆ connectedComponentIn S (g q) := by
    intro q hq
    apply (isPreconnected_connectedComponentIn.image g hc.continuousOn).subset_connectedComponentIn
      ⟨q, mem_connectedComponentIn hq, rfl⟩
    rintro _ ⟨r, hr, rfl⟩
    exact hS r (connectedComponentIn_subset _ _ hr)
  apply subset_antisymm (sub p hp)
  intro r hr
  have h2 := sub (g p) (hS p hp)
  rw [hinv] at h2
  exact ⟨g r, h2 ⟨r, hr, rfl⟩, hinv r⟩

/-- **BBH Theorem 4.2 b).** Every generator of `Γ̄` maps `V(C)_smooth` onto itself, and maps the
connected component of `p` in `V(C)_smooth` onto the connected component of its image. The same holds
for `V(C)`. -/
theorem bbh_thm_4_2b (C : ℝ) (i : Fin 5) :
    genMap i '' VCs C = VCs C ∧
    (∀ p ∈ VCs C, genMap i '' connectedComponentIn (VCs C) p =
      connectedComponentIn (VCs C) (genMap i p)) ∧
    (∀ p ∈ VC C, genMap i '' connectedComponentIn (VC C) p =
      connectedComponentIn (VC C) (genMap i p)) := by
  refine ⟨?_, fun p hp => image_connectedComponentIn_invol (continuous_genMap i) (genMap_invol i)
      (fun t ht => genMap_VCs i ht) hp,
    fun p hp => image_connectedComponentIn_invol (continuous_genMap i) (genMap_invol i)
      (fun t ht => genMap_VC i ht) hp⟩
  apply subset_antisymm
  · rintro _ ⟨t, ht, rfl⟩; exact genMap_VCs i ht
  · intro t ht; exact ⟨genMap i t, genMap_VCs i ht, genMap_invol i t⟩

end QuiverMutation.BBH
