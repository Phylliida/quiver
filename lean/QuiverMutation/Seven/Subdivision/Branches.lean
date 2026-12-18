import QuiverMutation.Seven.Subdivision.Incidence

namespace QuiverMutation.Seven
open Patterns
variable {m : ℕ} {Q : Mat m} {H : Finset (Fin m)}

def links (Q : Mat m) (x : Fin m) := Finset.univ.filter fun y => Q x y ≠ 0
lemma Slim.bound {i} (a : Slim Q i) : (links Q i).card ≤ 2 := by
  by_contra! l
  obtain ⟨x,hx,y,hy,z,hz,ne,nx,ny⟩ := Finset.two_lt_card.mp l
  simp only [links,Finset.mem_filter,Finset.mem_univ,true_and] at hx hy hz
  exact (a x y z hx hy hz).elim ne (fun q => q.elim ny nx)

def Branching (Q : Mat m) (H : Finset (Fin m)) := IsSkew Q ∧ ∀ i j, i ∉ H → j ∉ H →
    |Q i j| = 1 → 2 < (links Q i).card ∨ 2 < (links Q j).card
instance (Q : Mat m) (H : Finset (Fin m)) : Decidable (Branching Q H) := by unfold Branching;infer_instance

set_option maxHeartbeats 12000000 in
lemma Patterns.branches (h : Head) (s : Stem) (t : Tip) :
    Branching (matrix h s t) (slots h s t) := by
  cases h <;> cases s <;> cases t <;> decide +kernel
lemma Patterns.twin_branches : Branching twin {3} := by decide +kernel
end QuiverMutation.Seven
