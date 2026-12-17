import QuiverMutation.Plane.Connected
import QuiverMutation.Plane.Sweeps
import QuiverMutation.DyadicDecide.Main
/-! Scheduler completeness: the local geometric hypotheses imply acceptance.
The hypotheses are about unguarded bases and do not mention successes, fuel,
search order or selected paths. -/
namespace QuiverMutation.Plane
open Matrix ST DyadicDescent Dyadic
variable {n : ℕ} {U : Mat n} {b ref b' : Basis n} {sg : Query n} {φ : Fin n → ℝ}
    {J : ℕ}

theorem run_ok (law : Laws U φ sg J) {δ : ℝ} {k : ℕ}
    (win : ∀ s, Safe φ J s → ∀ i, Window δ k (heights φ s i))
    (f : ℕ) (r : Reach U φ sg b) (hf : energy δ k (heights φ b) < f) :
    ∃ out, run U sg J f b = some out ∧ Obtuse U out := by
  induction f generalizing b with
  | zero => omega
  | succ l ih =>
    have sb : Safe φ J b := ⟨law.box r,r.nn law.ex⟩
    have a : Active φ b b := ⟨fun _ => le_rfl,fun i hi => by linarith⟩
    rw [run]
    rcases epoch_ok law (n*(n-1)/2+1) b r a [] .nil (Or.inl rfl) (by simp) (by simp) with
      ⟨out,h,-,ho⟩|⟨out,h,r'⟩
    · rw [h]; exact ⟨out,rfl,ho⟩
    · have hlt := (epoch_restart law.ex sb (fun i => le_rfl) h).2.lt (win b sb)
      rw [h]; exact ih r' (by omega)

theorem reduce_of_laws {Q L : Mat n} (hs : IsSkew Q) (hu : UpperLabelled Q)
    (sd : SpectralData Q) (hg : Lᵀ * companion Q * L = U) (a : Fin n)
    (law : Laws U (heightRow U a sd.ρ) (oracle U a) J) (hc : IsConnected (Uᵀ - U)) :
    ∃ V, reduce U (oracle U a) J (levels U a J) = some V ∧ isConnectedB (V+Vᵀ) = true := by
  obtain ⟨out,hr,ho⟩ := run_ok law (fun s h => boxed_window hs hu sd hg law.tri a J h)
    (1+n*(levels U a J+1)) .init (by
      have := energy_le (((2:ℝ)^width U a J)^(n-1))⁻¹ (levels U a J)
        (heights (heightRow U a sd.ρ) (start (oracle U a)))
      omega)
  have h : reduce U (oracle U a) J (levels U a J) = some (gramM U out.slots) := by
    unfold start at hr;unfold Obtuse at ho
    simp only [reduce,hr,bind,Option.bind_some,if_pos ho];rfl
  exact ⟨_, h, cert_connected law.tri (reduce_sound law.tri h) hc⟩

/-- Geometrical implication for a transported order (proved in Plane.Complete). This is a
proposition, not an axiom. The bound uses the original input entry width. -/
def TransportLaws : Prop := ∀ {m : ℕ} {B Q L : Mat (m+1)} {σ : Equiv.Perm (Fin (m+1))},
  IsSkew B → IsSkew Q → UpperLabelled Q → IsConnected Q → IsWild Q →
  ∀ sd : SpectralData Q, IsTransport Q (companionAt B σ) L →
    Laws (companionAt B σ) (heightRow (companionAt B σ) 0 sd.ρ) (oracle (companionAt B σ) 0)
      (box (m+1) (maxAbs B))

lemma wild_of_laws (laws : TransportLaws) {m : ℕ} {B Q : Mat (m+1)} (hB : IsSkew B)
    (conn : IsConnected B) (hs : IsSkew Q) (hu : UpperLabelled Q) (hc : IsConnected Q)
    (hw : IsWild Q) (sd : SpectralData Q) {ks : List (Fin (m+1))} {π : Equiv.Perm (Fin (m+1))}
    (he : mutateSeq ks Q = relabel π B) : wild B = true := by
  have hΛ : ∃ o, InLambda B o := by
    obtain ⟨o,_,h,-⟩ := select_exists_lambda_cls hs hu hc hw sd 0 he
    exact ⟨o,h⟩
  obtain ⟨σ,e,sel,-,-,L,tr⟩ := selectD_complete hB hs hu hc hw sd he (windingOK B hB conn hΛ)
  have conn' : IsConnected ((companionAt B σ)ᵀ - companionAt B σ) := by
    rw [DecideW.transpose_sub_companionAt hB]; exact isConnected_relabel conn σ
  obtain ⟨V,hv,hc'⟩ := reduce_of_laws hs hu sd tr.1 0 (laws hB hs hu hc hw sd tr) conn'
  unfold wild; rw [sel]; dsimp only
  rw [(selectD_sound sel).1]
  have az : (⟨0, Nat.zero_lt_of_lt e.rp.isLt⟩ : Fin (m+1)) = 0 := Fin.ext rfl
  rw [az]
  rw [hv];exact hc'

lemma component_of_laws (laws : TransportLaws) {B : Mat n} (hB : IsSkew B) (hconn : IsConnected B)
    (h : MutationAcyclic B) : component B = true := by
  simp only [component,Bool.or_eq_true]
  by_cases ha : isAcyclicB B = true
  · exact Or.inl (Or.inl ha)
  obtain ⟨Q0, ks, π, hQs, hQup, hks, hmut⟩ := exists_acyclic_seed hB h
  obtain ⟨ks', π', heq⟩ := hmut
  have hQconn : IsConnected Q0 := isConnected_of_mutateSeq_eq hconn heq
  cases n with
  | zero => exact absurd (by simp [isAcyclicB, peel]) ha
  | succ m =>
    by_cases hpsd : IsPSD (cartan Q0)
    · obtain ⟨C⟩ := compSys_of hQs hQup hQconn hpsd (Nat.succ_pos m) hks
      exact Or.inl (Or.inr (decideUnitC_complete B hB C))
    · have hwild := isWild_of_not_psd Q0 hQs hQup hQconn hpsd
      obtain ⟨sd⟩ := spectralData_nonempty hQs hQup hQconn hwild
      exact Or.inr (wild_of_laws laws hB hconn hQs hQup hQconn hwild sd hks)

theorem staged_iff_of_laws (laws : TransportLaws) {B : Mat n} (hB : IsSkew B) :
    staged B = true ↔ MutationAcyclic B :=
  decideCompD_iff (fun M => component M)
    (fun _ hM hc => ⟨component_sound hM,component_of_laws laws hM hc⟩) n B hB
end QuiverMutation.Plane
