import QuiverMutation.TwoPages.Decide
import QuiverMutation.TwoPages.LoopCost

/-! The costed solver itself, not an existential choice of algorithm, is
bounded including negative instances. No spectral hypothesis is used. -/
namespace QuiverMutation.TwoPages
open Plane Plane.Bit Plane.Laurent Costed Dyadic Matrix
variable {n m : ℕ} {B : Mat (m+1)}

def trialsBill (n s : ℕ) := (n+1)*(scratch n s + recoveryBill n s)

theorem trials_cost (B : Mat n) (o : Equiv.Perm (Fin n)) (a : Fin n) :
    let U := companionAt B o
    (scan (trialC U (maxAbs B) a (data U) (anchorSigns U a a)) (List.finRange (n+1))).cost ≤
      trialsBill n (maxAbs B).size := by
  intro U
  unfold trialsBill
  conv_rhs => lhs; rw [←@List.length_finRange (n+1)]
  apply scan_cost
  intro j
  simp only [trialC,cost_bind,cost_tick,cost_pure,add_zero]
  exact Nat.add_le_add_left (recover_cost (room B o) (device_cost B o a j)) _

def examineBill (n s : ℕ) :=
  let b := bill n s
  block n s + (b + (b + (n*b + trialsBill n s)))

theorem examine_cost (B : Mat n) (o : Equiv.Perm (Fin n)) (a : Fin n) (f : Poly) :
    let U := companionAt B o
    (examine U (maxAbs B) a f (data U)).cost ≤ examineBill n (maxAbs B).size := by
  intro U
  let s := (maxAbs B).size
  have cr : (rootC (W n s) (SelC.aS n s) (data U)).cost ≤ bill n s := by
    rw [root_eq];exact cert_cost B o (by unfold W s;omega)
  have cd : (testP s (data U) (derivL (data U).f)).cost ≤ bill n s :=
    testP_cost B o ((deriv_span B o).mono (by unfold W;omega))
  have cs : (batch (fun i => testP s (data U) ((data U).K i a))).cost ≤ n * bill n s := by
    apply batch_le;intro i;exact testP_cost B o ((kernel_span B o i a).mono (by unfold W;omega))
  simp only [examine,examineBill,cost_bind,cost_tick]
  refine Nat.add_le_add_left (Nat.add_le_add cr (Nat.add_le_add cd (Nat.add_le_add cs ?_))) _
  split
  · simp only [batch_val,testP_val];exact trials_cost B o a
  · exact Nat.zero_le _

def orderBill (n s : ℕ) := buildBill (block n s) n s + examineBill n s

lemma order_cost (B : Mat n) (o : Equiv.Perm (Fin n)) (a : Fin n) (f : Poly) :
    (orderC B o a f).cost ≤ orderBill n (maxAbs B).size := by
  simp only [orderC,table_eq,cost_bind,build_val]
  exact Nat.add_le_add (build_cost _ B o) (examine_cost B o a _)

lemma indefinite_cost (hb : IsSkew B) (co : IsConnected B) (r a) :
    let s := (maxAbs B).size
    (indefiniteC B (power B) (sym B) r a).cost ≤ findBill (m+1) s + orderBill (m+1) s := by
  simp only [indefiniteC,cost_bind,find_val]
  apply Nat.add_le_add (find_cost hb co r)
  cases orderP B r with
  | none => exact Nat.zero_le _
  | some o => exact order_cost B o a _

def partPrice (n s : ℕ) := scans n s + (treeBill n s + (n*pivotBill n (2*(ratW n (s+1)+1)) +
  ((findBill n s + orderBill n s) + UnitAlgo.cExt n * gameWord n)))

theorem connected_cost (hb : IsSkew B) (co : IsConnected B) (r a) :
    (part B r a).cost ≤ partPrice (m+1) (maxAbs B).size := by
  rw [part,cost_bind,cost_tick,partPrice];apply Nat.add_le_add_left
  split
  · exact Nat.zero_le _
  simp only [cost_bind,tree_val,power_sym,class_val]
  apply Nat.add_le_add (tree_cost hb co)
  apply Nat.add_le_add (class_cost (A:=sym B) (s:=(maxAbs B).size+1) (mag_of_sym B) _ (initial _))
  cases classify (m+1) (ratM (sym B)) Finset.univ with
  | wild => exact (indefinite_cost hb co r a).trans (Nat.le_add_right _ _)
  | regular v => exact (game_cost B (v.getD 0)).trans (Nat.le_add_left _ _)
  | excess => exact Nat.zero_le _

theorem one_cost {B : Mat n} (hb : IsSkew B) (co : IsConnected B) :
    (one B).cost ≤ partPrice n (maxAbs B).size := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact connected_cost hb co _ _

def price (n s : ℕ) := splitBill n s + partPrice n s

theorem split_cost {z e : ℕ} (bound : ∀ i j, i ≤ z → j ≤ z → price i j ≤ e)
    (n : ℕ) (B : Mat n) (hb : IsSkew B) (hn : n ≤ z) (hs : (maxAbs B).size ≤ z) :
    (splitC n B).cost ≤ n*(e+e) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [splitC]
    | succ n =>
      have le : splitBill (n+1) (maxAbs B).size ≤ e := (Nat.le_add_right _ _).trans (bound _ _ hn hs)
      let S := Comp.closure B 0
      have hk : (Comp.vlist S).length ≤ n+1 := Fintype.card_fin (Comp.vlist S).length ▸ by
        simpa using (Fintype.card_le_of_injective _ (Comp.emb_injective S))
      have hw (C : Finset (Fin (n+1))) := (Nat.size_le_size (Comp.maxAbs_subM_le B C)).trans hs
      have pc := one_cost (Comp.subM_skew hb S) (Comp.isConnected_subM_closure hb 0)
      have p : (one (Comp.subM B S)).cost ≤ e :=
        pc.trans ((Nat.le_add_left _ _).trans (bound _ _ (hk.trans hn) (hw S)))
      have less := Comp.length_compl_lt B
      have q := (ih _ less (Comp.subM B Sᶜ) (Comp.subM_skew hb Sᶜ) (le_trans less.le hn) (hw Sᶜ)).trans
        (Nat.mul_le_mul_right (e+e) (Nat.le_of_lt_succ less))
      rw [splitC,Nat.succ_mul];simp only [cost_bind,cost_tick,table_eq]
      unfold S at p q;split
      · omega
      · rw [cost_pure];omega
end QuiverMutation.TwoPages
