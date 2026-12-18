import QuiverMutation.Plane.Free.TrialCost
import QuiverMutation.Plane.Free.Correct
/-! ## Component costs. Both the projected solver and the game are cap-free. -/
namespace QuiverMutation.Plane.Free
open Matrix Laurent Dyadic Bit Costed
variable {n m : ℕ} {B : Mat (m+1)}

theorem indefinite_cost (hb : IsSkew B) (co : IsConnected B) (r a : Fin (m+1)) :
    let s := (maxAbs B).size
    (indefiniteC (meter (m+1) s) B (power B) (sym B) r a).cost ≤ findBill (m+1) s + trialPay (m+1) s := by
  intro s
  simp only [indefiniteC,cost_bind,find_val]
  apply Nat.add_le_add (find_cost hb co r)
  cases orderP B r with
  | none => exact Nat.zero_le _
  | some o => exact trial_cost B o a _

def partPay (n s : ℕ) := scans n s + (treeBill n s + (n*pivotBill n (2*(ratW n (s+1)+1)) +
  ((findBill n s + trialPay n s) + (n+s+3)^40)))

theorem component_cost (hb : IsSkew B) (co : IsConnected B) (r a) :
    let s := (maxAbs B).size
    (componentC (meter (m+1) s) B r a).cost ≤ partPay (m+1) s := by
  intro s
  rw [componentC,cost_bind,cost_tick,partPay];apply Nat.add_le_add_left
  split
  · exact Nat.zero_le _
  simp only [cost_bind,tree_val,power_sym,class_val]
  apply Nat.add_le_add (tree_cost hb co)
  apply Nat.add_le_add (class_cost (A:=sym B) (s:=(maxAbs B).size+1) (mag_of_sym B) _ (Bit.initial _))
  cases Laurent.classify (m+1) (ratM (sym B)) Finset.univ with
  | wild => exact (indefinite_cost hb co r a).trans (Nat.le_add_right _ _)
  | regular v => exact (FreeGame.game_cost B (v.getD 0)).trans (Nat.le_add_left _ _)
  | excess => exact Nat.zero_le _

lemma part_cost {B : Mat n} (hb : IsSkew B) (co : IsConnected B) :
    (Free.part meter B).cost ≤ partPay n (maxAbs B).size := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact component_cost hb co _ _

def total (n s : ℕ) := splitBill n s + partPay n s
theorem components_cost {z e : ℕ}
    (bound : ∀ i j, i ≤ z → j ≤ z → total i j ≤ e)
    (n : ℕ) (B : Mat n) (hb : IsSkew B) (hn : n ≤ z) (hs : (maxAbs B).size ≤ z) :
    (Free.components meter n B).cost ≤ n*(e+e) := by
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
      have pc := Free.part_cost (Comp.subM_skew hb S) (Comp.isConnected_subM_closure hb 0)
      have p : (Free.part meter (Comp.subM B S)).cost ≤ e :=
        pc.trans ((Nat.le_add_left _ _).trans (bound _ _ (hk.trans hn) (hw S)))
      have less := Comp.length_compl_lt B
      have q := (ih _ less (Comp.subM B Sᶜ) (Comp.subM_skew hb Sᶜ) (le_trans less.le hn) (hw Sᶜ)).trans
        (Nat.mul_le_mul_right (e+e) (Nat.le_of_lt_succ less))
      rw [Free.components,Nat.succ_mul];simp only [cost_bind,cost_tick,table_eq]
      unfold S at p q;split
      · omega
      · rw [cost_pure];omega
end QuiverMutation.Plane.Free
