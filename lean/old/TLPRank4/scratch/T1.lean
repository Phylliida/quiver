import QuiverMutation.TLPRank4.Frozen
namespace QuiverMutation.TLP
open Matrix QuiverMutation QuiverMutation.COQ
variable {n : ℕ}
example {M : Mat n} {G : Fin n → Fin n → ℤ} {c u : Fin n} (hM : IsSkew M) (hu : u ≠ c) (h : M u c ≠ 0) :
    cost (mutate c M) (fstep M c G) u c = cost M G u c - (if M u c < 0 then 1 else 0) := by
  unfold cost fstep
  trace_state
  sorry
end QuiverMutation.TLP
