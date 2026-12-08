import QuiverMutation.PAIndep.Repr
import QuiverMutation.PAIndep.Embed
import QuiverMutation.Tang.Main
import QuiverMutation.KDesc.BusyBeaver
open QuiverMutation Tang KDesc Nat.Partrec
set_option maxHeartbeats 1000000 in
theorem PAIndep.certPred_computable_raw' (c : Code) :
    ComputablePred fun p : ℕ × ℕ => MutEquivWithin p.2 tangB0 (tangQuiver c p.1) := by
  have hq : Computable fun p : ℕ × ℕ => tangQuiver c p.1 :=
    tangQuiver_computable.comp (Computable.const c) Computable.fst
  have h : Computable fun p : ℕ × ℕ => (tangQuiver c p.1, p.2) := hq.pair Computable.snd
  obtain ⟨D, hD⟩ := computablePred_within (tangB0 : Mat tangN)
  exact ⟨fun p => D (tangQuiver c p.1, p.2), hD.comp h⟩
theorem certPred_computable_raw2 (c : Code) :
    ComputablePred fun p : ℕ × ℕ => MutEquivWithin p.2 tangB0 (tangQuiver c p.1) := by
  have hq : Computable fun p : ℕ × ℕ => tangQuiver c p.1 :=
    tangQuiver_computable.comp (Computable.const c) Computable.fst
  have h : Computable fun p : ℕ × ℕ => (tangQuiver c p.1, p.2) := hq.pair Computable.snd
  obtain ⟨D, hD⟩ := computablePred_within (tangB0 : Mat tangN)
  exact ⟨fun p => D (tangQuiver c p.1, p.2), hD.comp h⟩
