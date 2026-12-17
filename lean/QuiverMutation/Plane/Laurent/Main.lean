import QuiverMutation.Plane.Laurent.Seed

/-! # The direct Laurent decision procedure

`direct_iff` proves both answers correct on every skew-symmetric integer
matrix. Unlike `Plane.staged`, the executable procedure calls neither
`Dyadic.selectD` nor `decideUnitC`. It uses one Schur-selected extension
game or one order computed from the Laurent adjugate. -/
namespace QuiverMutation.Plane.Laurent
open Matrix Dyadic UnitAlgo
variable {n m : ℕ}

def oneGame (B : Mat n) (v : Fin n) : Bool := guardOK B && (extC B v).val

def connected (B : Mat (m+1)) (r a : Fin (m+1)) : Bool :=
  if isAcyclicB B then true else
  match branch (sym B) with
  | .wild => indefinite B r a
  | .regular v => oneGame B (v.getD 0)
  | .excess => false

def part : {n : ℕ} → Mat n → Bool
  | 0, _ => true
  | _+1, B => connected B 0 0

lemma game_sound {B : Mat n} (hb : IsSkew B) {v : Fin n} (h : oneGame B v = true) :
    MutationAcyclic B := by
  rw [oneGame,Bool.and_eq_true] at h
  obtain ⟨_,he⟩ := h
  obtain ⟨M,ms,rfl,hc⟩ := extC_sound he
  exact ⟨ms,isAcyclic_of_checkC (mutateSeq_isSkew ms hb) hc⟩

theorem connected_sound {B : Mat (m+1)} (hb : IsSkew B) {r a : Fin (m+1)}
    (h : connected B r a = true) : MutationAcyclic B := by
  unfold connected at h; split at h
  · rename_i ac; exact ⟨[],by simpa using (isAcyclicB_iff hb).mp ac⟩
  split at h
  · exact indefinite_sound hb h
  · exact game_sound hb h
  · cases h

theorem connected_complete {B : Mat (m+1)} (hb : IsSkew B) (conn : IsConnected B)
    (r a : Fin (m+1)) (h : MutationAcyclic B) : connected B r a = true := by
  unfold connected;split
  · rfl
  obtain ⟨Q,ks,π,sk,up,he,hm⟩ := exists_acyclic_seed hb h
  obtain ⟨ks',π',he'⟩ := hm
  have co := isConnected_of_mutateSeq_eq conn he'
  by_cases ps : IsPSD (cartan Q)
  · obtain ⟨C⟩ := compSys_of sk up co ps (Nat.succ_pos _) he
    obtain ⟨v,eq,hv⟩ := reserved hb conn sk up he C
    rw [eq];change oneGame B _ = true;rw [oneGame,Bool.and_eq_true];exact ⟨guard_all hb C [],extC_complete hb C hv⟩
  · have wi := isWild_of_not_psd Q sk up co ps
    obtain ⟨sd⟩ := spectralData_nonempty sk up co wi
    obtain ⟨o,L,compat,tr,_,_⟩ := select_exists_lambda_cls sk up co wi sd r he
    have neg := not_psd hb conn compat sk up tr ps
    rw [branch_wild (label_sym hb conn compat) neg]
    exact indefinite_complete hb conn ⟨sk,up,co,wi⟩ sd he r a

/-- Both the Laurent column and the descent anchor may be chosen freely. -/
theorem connected_iff {B : Mat (m+1)} (hb : IsSkew B) (conn : IsConnected B) (r a : Fin (m+1)) :
    connected B r a = true ↔ MutationAcyclic B :=
  ⟨connected_sound hb,connected_complete hb conn r a⟩

theorem part_iff {B : Mat n} (hb : IsSkew B) (conn : IsConnected B) :
    part B = true ↔ MutationAcyclic B := by
  cases n with
  | zero =>
    constructor
    · exact fun _ => ⟨[],by apply (isAcyclicB_iff hb).mp; simp [isAcyclicB,peel]⟩
    · exact fun _ => rfl
  | succ m => exact connected_iff hb conn 0 0
end QuiverMutation.Plane.Laurent

namespace QuiverMutation.Plane
variable {n : ℕ} {B : Mat n}

/-- Connected components, Laurent column 0, descent anchor 0. -/
def direct (B : Mat n) : Bool := Dyadic.decideCompD (fun M => Laurent.part M) n B

/-- **Correctness of the direct Laurent solver**, including empty and disconnected inputs. -/
theorem direct_iff (hb : IsSkew B) : direct B = true ↔ MutationAcyclic B :=
  Dyadic.decideCompD_iff (fun M => Laurent.part M) (fun _ h c => Laurent.part_iff h c) n B hb

theorem direct_false_iff (hb : IsSkew B) : direct B = false ↔ ¬ MutationAcyclic B := by
  rw [←direct_iff hb];simp

/-- Consequence, not an ingredient of the direct proof. -/
theorem direct_eq_staged (hb : IsSkew B) : direct B = staged B := by
  apply Bool.eq_iff_iff.mpr; rw [direct_iff hb,staged_iff hb]
end QuiverMutation.Plane
