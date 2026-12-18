import QuiverMutation.Seven.Subdivision.Interior

/-! # A minimal first exit has at most twenty-five vertices -/
namespace QuiverMutation.Seven.Subdivision
open Patterns
variable {n m : ℕ} {M : Mat n} {k : Fin n} {Q : Mat m} {H : Finset (Fin m)} {L : Layout m n}

def PortsBound {m} (H : Finset (Fin m)) := (Finset.univ \ H).card ≤ 6 ∧ H.card ≤ 3
instance (H : Finset (Fin m)) : Decidable (PortsBound H) := by unfold PortsBound;infer_instance
lemma ports (h : Head) (s : Stem) (t : Tip) : PortsBound (slots h s t) := by
  cases h <;> cases s <;> cases t <;> decide +kernel

namespace Stage
variable (s : Stage M k Q H L)
include s
open scoped Classical
lemma size_le (a : PortsBound H) :
    n ≤ 6 + (∑ i ∈ H, (L.len i - 1)) + (if k ∈ L.used H then 0 else 1) := by
  classical
  let I := (Finset.univ \ H).image L.e
  let J (i) := (Finset.Ico 1 (L.len i)).image (L.path i)
  let U := I ∪ H.biUnion J
  have sub : ∀ v ∈ L.used H, v ∈ U := by
    intro v h;rcases s.fit.roles h with ⟨i,b,rfl⟩|⟨i,h0,j,l,u,rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,b⟩,rfl⟩)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,h0,Finset.mem_image.mpr ⟨j,Finset.mem_Ico.mpr ⟨l,u⟩,rfl⟩⟩)
  have b : I.card ≤ 6 := Finset.card_image_le.trans a.1
  have j (i) (_ : i ∈ H) : (J i).card ≤ L.len i - 1 :=
    Finset.card_image_le.trans (by rw [Nat.card_Ico])
  have c : U.card ≤ 6 + ∑ i ∈ H, (L.len i - 1) := (Finset.card_union_le _ _).trans
    (Nat.add_le_add b (Finset.card_biUnion_le.trans (Finset.sum_le_sum j)))
  split
  next hit =>
    have all : Finset.univ ⊆ U := fun v _ => sub v (by by_cases e : v=k; exact e.symm ▸ hit;exact s.full _ e)
    simpa using (Finset.card_le_card all).trans c
  next miss =>
    have all : Finset.univ ⊆ insert k U := by
      intro v _; by_cases e : v=k
      · exact Finset.mem_insert.mpr (.inl e)
      exact Finset.mem_insert_of_mem (sub v (s.full v e))
    simpa using (Finset.card_le_card all).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right c _))

lemma exterior (out : k ∉ L.used H) (q : H.card ≤ 3) : ∑ i ∈ H, (L.len i - 1) ≤ 18 := by
  have a := s.packing out
  calc
    _ ≤ ∑ i ∈ H, (4 * (L.len i / 4) + 2) := Finset.sum_le_sum fun _ _ => by omega
    _ ≤ 18 := by rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,smul_eq_mul];omega

lemma rank_inside (a : PortsBound H) (ink : k ∈ L.used H) : n ≤ 21 := by
  have b := s.size_le a;rw [if_pos ink] at b; have := s.inner ink a.2;omega
lemma rank_outside (a : PortsBound H) (out : k ∉ L.used H) : n ≤ 25 := by
  have b := s.size_le a;rw [if_neg out] at b; have := s.exterior out a.2;omega
lemma rank (a : PortsBound H) : n ≤ 25 := by
  by_cases g : k ∈ L.used H
  · have := s.rank_inside a g;omega
  exact s.rank_outside a g
end Stage
end QuiverMutation.Seven.Subdivision
