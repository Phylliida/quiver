import QuiverMutation.Plane.Bit.Selector
/-! Split connected components and accumulate charges. The proof uses the
fact that the computed submatrix really is connected, not that the quiver
is a positive instance. -/
namespace QuiverMutation.Plane.Bit
open Matrix Laurent Dyadic Costed
variable {n : ℕ}

def runPart : {n : ℕ} → Mat n → Costed Bool
  | 0, _ => pure true
  | _+1, B => partC B 0 0

@[simp] theorem runPart_val (B : Mat n) : (runPart B).val = Laurent.part B := by
  cases n with
  | zero => rfl
  | succ n => exact part_val B 0 0

lemma runPart_cost {B : Mat n} (hb : IsSkew B) (co : IsConnected B) :
    (runPart B).cost ≤ partBill n (maxAbs B).size := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact part_cost hb co _ _

/-- Form the component and complement lists, two dense submatrices,
and read the closure (≤n rounds of scans on n² directed pairs). -/
def splitBill (n s : ℕ) := 32*(n+2)^5 * (s+n+3)^2

def components : (n : ℕ) → Mat n → Costed Bool
  | 0,_ => pure true
  | n+1,B => do
    tick (splitBill (n+1) (maxAbs B).size)
    let S := Comp.closure B 0
    let y ← runPart (table (Comp.subM B S))
    if y then components _ (table (Comp.subM B Sᶜ)) else pure false
termination_by n => n
decreasing_by exact Comp.length_compl_lt B

theorem components_val (n : ℕ) (B : Mat n) : (components n B).val = direct B := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [direct,components,decideCompD];rfl
    | succ n =>
      rw [components,direct,decideCompD];simp only [val_bind,table_eq,runPart_val]
      cases Laurent.part (Comp.subM B (Comp.closure B 0)) with
      | false => rfl
      | true => exact ih _ (Comp.length_compl_lt B) _

def cell (n s : ℕ) := splitBill n s + partBill n s

theorem components_cost {z e : ℕ}
    (bound : ∀ i j, i ≤ z → j ≤ z → cell i j ≤ e)
    (n : ℕ) (B : Mat n) (hb : IsSkew B) (hn : n ≤ z) (hs : (maxAbs B).size ≤ z) :
    (components n B).cost ≤ n*(e+e) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [components]
    | succ n =>
      have le : splitBill (n+1) (maxAbs B).size ≤ e := (Nat.le_add_right _ _).trans (bound _ _ hn hs)
      let S := Comp.closure B 0
      have hk : (Comp.vlist S).length ≤ n+1 := Fintype.card_fin (Comp.vlist S).length ▸ by
        simpa using (Fintype.card_le_of_injective _ (Comp.emb_injective S))
      have hw (C : Finset (Fin (n+1))) := (Nat.size_le_size (Comp.maxAbs_subM_le B C)).trans hs
      have pc := runPart_cost (Comp.subM_skew hb S) (Comp.isConnected_subM_closure hb 0)
      have p : (runPart (Comp.subM B S)).cost ≤ e :=
        pc.trans ((Nat.le_add_left _ _).trans (bound _ _ (hk.trans hn) (hw S)))
      have less := Comp.length_compl_lt B
      have q := (ih _ less (Comp.subM B Sᶜ) (Comp.subM_skew hb Sᶜ) (le_trans less.le hn) (hw Sᶜ)).trans
        (Nat.mul_le_mul_right (e+e) (Nat.le_of_lt_succ less))
      rw [components,Nat.succ_mul];simp only [cost_bind,cost_tick,table_eq]
      unfold S at p q;split
      · omega
      · rw [cost_pure];omega
end QuiverMutation.Plane.Bit

namespace QuiverMutation.Plane
/-- Costed, cached Laurent decision algorithm. -/
def directC {n : ℕ} (B : Mat n) := Bit.components n B
@[simp] theorem directC_val {n : ℕ} (B : Mat n) : (directC B).val = direct B := Bit.components_val n B

theorem directC_iff {n : ℕ} {B : Mat n} (hb : IsSkew B) :
    (directC B).val = true ↔ MutationAcyclic B := by rw [directC_val,direct_iff hb]
end QuiverMutation.Plane
