import QuiverMutation.TwoPages.Good
import QuiverMutation.TwoPages.Query
/-! §5. Apply the adjacent sweep barrier to the strict height. This proof
uses the interval argument on reachable states; it does not assume a bound
on any nonzero sign query at an arbitrary (possibly spurious) basis. -/
namespace QuiverMutation.TwoPages
open Plane Matrix ST DyadicDescent Dyadic
variable {n : ℕ} {Q L B U : Mat n} {sg : Query n} {φ : Fin n → ℝ} {β : ℕ}
    {o : Equiv.Perm (Fin n)}

private theorem safe_run (g : Good U φ β) (law : Laws U φ sg (box n β))
    (f : ℕ) {b : Basis n} (r : Plane.Reach U φ sg b)
    (hf : energy (((H0 n β:ℝ)^(2*n))⁻¹) (boxExp n β.size) (heights φ b) < f) :
    ∃ out, run U sg (box n β) f b = some out ∧ Obtuse U out := by
  induction f generalizing b with
  | zero => omega
  | succ l ih =>
    have sb : Safe φ (box n β) b := ⟨law.box r,r.nn law.ex⟩
    have act : Active φ b b := ⟨fun _ => le_rfl, fun i hi => by linarith⟩
    rw [run]
    rcases epoch_ok law (n*(n-1)/2+1) b r act [] .nil (Or.inl rfl) (by simp) (by simp) with
      ⟨out,h,-,ho⟩|⟨out,h,r'⟩
    · rw [h]; exact ⟨out,rfl,ho⟩
    · have hlt := (epoch_restart law.ex sb (fun i => le_rfl) h).2.lt (g.window law.ex r)
      rw [h]; exact ih r' (by omega)

theorem strict_reduce (ht : IsUnitri U) (g : Good U φ β) (ex : ExactHeight sg φ)
    (conn : IsConnected (Uᵀ - U)) :
    ∃ V, reduce U sg (box n β) (boxExp n β.size) = some V ∧ isConnectedB (V+Vᵀ) = true := by
  obtain ⟨out,hr,ho⟩ := safe_run g (g.atlas.laws ht ex) (1+n*(boxExp n β.size+1)) .init (by
    have := energy_le (((H0 n β:ℝ)^(2*n))⁻¹) (boxExp n β.size) (heights φ (start sg));omega)
  have h : reduce U sg (box n β) (boxExp n β.size) = some (gramM U out.slots) := by
    unfold start at hr;unfold Obtuse at ho
    simp only [reduce,hr,bind,Option.bind_some,if_pos ho];rfl
  exact ⟨_,h,cert_connected ht (reduce_sound ht h) conn⟩

/-- The algebraic grid has exactly `n+1` trials. One of these actually
returns a connected obtuse matrix on any transported wild order. -/
theorem grid_complete (hb : IsSkew B) (conn : IsConnected B) (hq : Base Q)
    (sd : SpectralData Q) (tr : IsTransport Q (companionAt B o) L) (a : Fin n) :
    ∃ j : Fin (n+1), ∃ V, reduce (companionAt B o) (ask (companionAt B o) a j)
        (box n (maxAbs B)) (boxExp n (maxAbs B).size) = some V ∧ isConnectedB (V+Vᵀ) = true := by
  obtain ⟨j,⟨g⟩⟩ := good_trial hq sd tr a
  refine ⟨j,strict_reduce (companion_isUnitri _) g (ask_exact hq sd tr.1 (companion_isUnitri _) a j) ?_⟩
  rw [DecideW.transpose_sub_companionAt hb];exact isConnected_relabel conn o
end QuiverMutation.TwoPages
