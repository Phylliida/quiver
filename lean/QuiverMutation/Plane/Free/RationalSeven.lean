import QuiverMutation.Plane.Free.ArithmeticPart
/-! # Deciding mutation-acyclicity in O(n⁷(s+1)) rational-arithmetic blocks

Here `s=(maxAbs B).size`. This is a block tariff for arithmetic and comparisons,
not a count of bit operations, memory accesses, or Lean runtime instructions.
The algorithm has no bound on the number of crossings or division quotient
as an input. Polynomial bit complexity in a different tariff is given by
`projected_in_P`. -/
namespace QuiverMutation.Plane.Free.Arithmetic
open Matrix Bit Dyadic Costed
variable {n : ℕ} {B : Mat n}

def boundPart (n s : ℕ) := 125000000 * n^7 * (s+1)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 6000 in
lemma price (n s : ℕ) : partCharge (n+1) s ≤ boundPart (n+1) s := by
  unfold partCharge treeCharge chord selectBill costColumn detBill detLen entryLen
    orderBill setupBill checkBill pointBill gateDepth anchorDepth precision
    queryBill probeCharge evalCharge depth overhead derivW laurentW inputW
    berkW perLevel momentW Sample.steps Sample.expX Sample.len Sample.size extent probeW
    Ledger.width Ledger.logBank Ledger.logWeight Ledger.logUnit Ledger.logTime sharpK
    lengthD normExp SelC.bB Game.sumBill Game.billFast Game.setup Game.roundCost
    Game.pickCost Game.walkBill Game.node UnitAlgo.fuel UnitAlgo.cMut UnitAlgo.cCheck
    UnitAlgo.cAnc Scalar.allowed boundPart
  ring_nf
  gcongr <;> norm_num

lemma charged (hb : IsSkew B) (hc : IsConnected B) : (part B).cost ≤ boundPart n (maxAbs B).size := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ l => exact (part_bound hb hc).trans (price l _)

lemma sum_charge {b c s t w : ℕ} (r : b+c = n) (le : s ≤ w) (lt : t ≤ w) :
    boundPart b s + boundPart c t ≤ boundPart n w := by
  subst n;unfold boundPart
  calc _ ≤ 125000000*b^7*(w+1) + 125000000*c^7*(w+1) := by gcongr
       _ ≤ 125000000*(b*(b+c)^6)*(w+1) + 125000000*(c*(b+c)^6)*(w+1) := by
         rw [pow_succ' b 6,pow_succ' c 6];gcongr <;> omega
       _ = _ := by ring

/-- One closure scan and extraction of both submatrices. -/
def splitCharge (n : ℕ) := 32*(n+2)^5

def components : (n : ℕ) → Mat n → Costed Bool
  | 0,_ => pure true
  | l+1,B => do
    tick (splitCharge (l+1))
    let S := Comp.closure B 0
    let y ← part (table (Comp.subM B S))
    if y then components _ (table (Comp.subM B Sᶜ)) else pure false
termination_by n => n
decreasing_by exact Comp.length_compl_lt B

lemma comps_val (n : ℕ) (B : Mat n) : (components n B).val = (Free.components reference n B).val := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [components,Free.components]
    | succ l =>
      rw [components,Free.components];simp only [val_bind,table_eq,part_value]
      split
      · exact ih _ (Comp.length_compl_lt B) _
      · rfl

lemma comps_cost (n : ℕ) (B : Mat n) (hb : IsSkew B) :
    (components n B).cost ≤ boundPart n (maxAbs B).size + n*splitCharge n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [components];exact Nat.zero_le _
    | succ l =>
      let S := Comp.closure B 0
      have size : (Comp.vlist S).length + (Comp.vlist Sᶜ).length = l+1 := by
        rw [Comp.length_vlist,Comp.length_vlist,Finset.card_compl,Fintype.card_fin]
        exact Nat.add_sub_of_le (show S.card ≤ l+1 by simpa using Finset.card_le_univ S)
      have le (T : Finset (Fin (l+1))) := Nat.size_le_size (Comp.maxAbs_subM_le B T)
      have sum := sum_charge size (le S) (le Sᶜ)
      have a := charged (Comp.subM_skew hb S) (Comp.isConnected_subM_closure hb 0)
      have lt : (Comp.vlist Sᶜ).length < l+1 := Comp.length_compl_lt B
      have b := ih _ lt _ (Comp.subM_skew hb Sᶜ)
      have d : (Comp.vlist Sᶜ).length * splitCharge (Comp.vlist Sᶜ).length ≤ l*splitCharge (l+1) := by
        unfold splitCharge;gcongr; omega
      rw [components,Nat.succ_mul];simp only [cost_bind,cost_tick,table_eq]
      unfold S at a b d sum;split
      · omega
      · rw [cost_pure];omega

lemma sum_le (n s : ℕ) : boundPart n s + n*splitCharge n ≤ 126000000*n^7*(s+1) := by
  cases n with
  | zero => simp [boundPart]
  | succ n => unfold boundPart splitCharge;ring_nf;gcongr <;> norm_num
end QuiverMutation.Plane.Free.Arithmetic

namespace QuiverMutation.Plane.Free
variable {n : ℕ} {B : Mat n}
/-- The cached rational machine, including selection and the regular branch. -/
def rationalC (B : Mat n) := Arithmetic.components n B

theorem rationalC_iff (hb : IsSkew B) : (rationalC B).val = true ↔ MutationAcyclic B := by
  rw [rationalC,Arithmetic.comps_val];exact components_iff Arithmetic.reference hb

theorem rationalC_eq (hb : IsSkew B) : (rationalC B).val = (projectedC B).val := by
  apply Bool.eq_iff_iff.mpr;rw [rationalC_iff hb,projectedC_iff hb]

theorem rationalC_cost (hb : IsSkew B) : (rationalC B).cost ≤ 126000000*n^7*((maxAbs B).size+1) :=
  (Arithmetic.comps_cost n B hb).trans (Arithmetic.sum_le _ _)

/-- End-to-end correctness and rational-arithmetic block bound for the same
executable, on every skew-symmetric input, including negative instances. -/
theorem rational_seven (hb : IsSkew B) :
    ((rationalC B).val = true ↔ MutationAcyclic B) ∧
    (rationalC B).cost ≤ 126000000*n^7*((maxAbs B).size+1) :=
  ⟨rationalC_iff hb,rationalC_cost hb⟩
end QuiverMutation.Plane.Free
