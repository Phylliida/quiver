import QuiverMutation.Plane.FreeGame.Valid
import QuiverMutation.Plane.FreeGame.Count
import QuiverMutation.Plane.Bit.Degree

/-! The single Schur-reserved game. The number of positive moves is bounded
in the *proof*, not used as a limit on execution. The orbit and test
operate on the actual quiver even at each insertion of a strict subset. -/
namespace QuiverMutation.Plane.FreeGame
open Laurent UnitAlgo Costed
variable {n m : ℕ}

/-- Charge the initial input scan separately. The subsequent word multiplier
covers the source-game counters in the sense of `Bit.gameWord`; Schur
already has a bit charge, which we conservatively scale by this factor too. -/
def oneGameC (B : Mat n) (v : Fin n) : Costed Bool := do
  tick (n*n*((maxAbs B).size+1))
  if guardOK B then
    let x := extendC B v
    ⟨x.val,x.cost*Bit.gameWord n⟩
  else pure false

lemma one_val (B : Mat n) (v : Fin n) :
    (oneGameC B v).val = (guardOK B && (extendC B v).val) := by
  rw [oneGameC,val_bind];cases guardOK B <;> rfl

theorem game_sound {B : Mat n} (hb : IsSkew B) {v : Fin n} (h : (oneGameC B v).val = true) :
    MutationAcyclic B := by
  rw [one_val,Bool.and_eq_true] at h
  obtain ⟨M,ms,rfl,hc⟩ := extendC_sound h.2
  exact ⟨ms,isAcyclic_of_checkC (mutateSeq_isSkew ms hb) hc⟩

theorem game_complete {B : Mat (m+1)} (hb : IsSkew B) (co : IsConnected B)
    {v : Option (Fin (m+1))} (br : branch (sym B) = .regular v) (h : MutationAcyclic B) :
    (oneGameC B (v.getD 0)).val = true := by
  obtain ⟨Q,ks,π,sk,up,he,hm⟩ := exists_acyclic_seed hb h
  obtain ⟨ks',π',he'⟩ := hm
  have c := isConnected_of_mutateSeq_eq co he'
  have pd : IsPSD (cartan Q) := by
    by_contra neg
    have wild := isWild_of_not_psd Q sk up c neg
    obtain ⟨sd⟩ := spectralData_nonempty sk up c wild
    obtain ⟨o,L,compat,tr,_,_⟩ := select_exists_lambda_cls sk up c wild sd 0 he
    have nop := not_psd hb co compat sk up tr neg
    rw [branch_wild (label_sym hb co compat) nop] at br;cases br
  obtain ⟨C⟩ := compSys_of sk up c pd (Nat.succ_pos _) he
  obtain ⟨w,eq,hw⟩ := reserved hb co sk up he C
  rw [br] at eq;cases eq
  rw [one_val,Bool.and_eq_true]
  exact ⟨guard_all hb C [],extendC_complete hb C hw⟩

theorem game_iff {B : Mat (m+1)} (hb : IsSkew B) (co : IsConnected B)
    {v : Option (Fin (m+1))} (br : branch (sym B) = .regular v) :
    (oneGameC B (v.getD 0)).val = true ↔ MutationAcyclic B :=
  ⟨game_sound hb, game_complete hb co br⟩

def bound (n s : ℕ) := n*n*(s+1) + total n*Bit.gameWord n
lemma charged (B : Mat n) (v : Fin n) : (oneGameC B v).cost ≤ bound n (maxAbs B).size := by
  rw [oneGameC,cost_bind,cost_tick,bound];apply Nat.add_le_add_left
  split
  · exact Nat.mul_le_mul_right _ (cost_extendC_le B v)
  · exact Nat.zero_le _

open Bit.Grade (G X Y)
private def grade : G :=
  let p := Bit.Grade.scans X 1 + (Bit.Grade.cCheck X + X*Bit.Grade.pivotBill X (2*(Bit.Grade.ratW X 1+1)))
  let b := p + Bit.Grade.fuel X * Bit.Grade.cRound X
  X*X*(Y+1) + ((X+2)*b + 3*X + Bit.Grade.cCheck X)*Bit.Grade.gameWord X
lemma grade_eq (n s : ℕ) : grade.fn n s = bound n s := rfl

private lemma small {n s z : ℕ} (hz : 1 ≤ z) (hn : n ≤ z) (hs : s ≤ z) :
    bound n s ≤ bound 1 1 * z^14 := by
  have e := grade.ok n s z hz hn hs
  rw [grade_eq, grade_eq, show grade.deg = 14 by rfl] at e
  exact e

private lemma constant : bound 1 1 ≤ 3^26 := by decide +kernel

private lemma ab {n s : ℕ} : bound n s ≤ (n+s+3)^40 := by
  let z := n+s+3
  have hz : 3 ≤ z := by unfold z;omega
  have h : bound n s ≤ bound 1 1 * z^14 := small (by omega) (by unfold z;omega) (by unfold z;omega)
  have hc : bound 1 1 ≤ z^26 := constant.trans (Nat.pow_le_pow_left hz _)
  calc bound n s ≤ bound 1 1 * z^14 := h
       _ ≤ z^26 * z^14 := Nat.mul_le_mul_right _ hc
       _ = z^40 := (pow_add z 26 14).symm

theorem game_cost (B : Mat n) (v : Fin n) : (oneGameC B v).cost ≤ (n+(maxAbs B).size+3)^40 :=
  (charged B v).trans ab
end QuiverMutation.Plane.FreeGame
