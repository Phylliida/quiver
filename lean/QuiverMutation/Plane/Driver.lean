import QuiverMutation.Plane.Width
import QuiverMutation.Plane.Divide
import QuiverMutation.DyadicDecide.Decide

/-! # Staging driver for the on-wall search

This combines the prior **winding-order selector** and unit algorithm with
the new exact on-wall reduction. It does not yet implement the direct Laurent
selector. The previous dyadic descent and precision loop are *not* called.
This file gives soundness. The converse is `staged_complete` in `Plane.Complete`.
-/
namespace QuiverMutation.Plane
open Matrix Dyadic
variable {n : ℕ}

/-- Coordinate box in (7.3), with no floating-point logarithms. -/
def box (n β : ℕ) : ℕ :=
  let D := (2*n*(1+β))^(2*n)
  let H := D^(5*n)
  let M₀ := 4^n * H^(3*n)
  let M₁ := (1+n*D) * M₀
  D * (1+β)^(n-1) * M₁^2

def wild (B : Mat n) : Bool :=
  match selectD B with
  | none => false
  | some (_,e) =>
    let J := box n (maxAbs B)
    let a : Fin n := ⟨0, Nat.zero_lt_of_lt e.rp.isLt⟩
    match reduce e.U (oracle e.U a) J (levels e.U a J) with
    | none => false
    | some V => isConnectedB (V + Vᵀ)

def component (B : Mat n) : Bool := isAcyclicB B || (decideUnitC B).val || wild B

def staged (B : Mat n) : Bool := decideCompD (fun B => component B) n B

theorem wild_sound {B : Mat n} (hB : IsSkew B) (h : wild B = true) : MutationAcyclic B := by
  unfold wild at h
  split at h
  · cases h
  · rename_i σ e he
    obtain ⟨eq,hroot,hlam⟩ := selectD_sound he
    dsimp only at h
    split at h
    · cases h
    · rename_i V hv
      have hu : IsUnitri e.U := by rw [eq]; exact companion_isUnitri _
      obtain ⟨ht,ho,L,hg,hr⟩ := reduce_sound hu hv
      rw [eq] at hg hroot hlam
      exact wild_yes hB σ ht ho hg hr h hroot e.rp hlam

theorem component_sound {B : Mat n} (hB : IsSkew B) (h : component B = true) : MutationAcyclic B := by
  simp only [component, Bool.or_eq_true] at h
  rcases h with (h|h)|h
  · exact ⟨[], by simpa using (isAcyclicB_iff hB).1 h⟩
  · exact decideUnitC_sound B hB h
  · exact wild_sound hB h

/-- YES implies mutation-acyclicity for every skew integer matrix, including
empty and disconnected inputs. The converse is in `Plane.Complete`. -/
theorem staged_sound {B : Mat n} (hB : IsSkew B) (h : staged B = true) : MutationAcyclic B :=
  decideCompD_sound (fun M => component M) (fun _ hM hm => component_sound hM hm) n B hB h

end QuiverMutation.Plane
