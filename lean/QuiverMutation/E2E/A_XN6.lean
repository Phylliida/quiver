import QuiverMutation.E2E.A_XFrame
import QuiverMutation.E2E.A_N6Final

/-!
# E2E (A9): Theorem X′ discharges the hypothesis of `decidePolyN6`

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A9)/(A10). `A_N6Final.lean` proves `decidePolyN6` correct given
`WildFrameXStmt` (the statement of Theorem X′ as a proposition, `A_N6Run.lean`). `wild_frame_X` (`A_XFrame.lean`)
proves it (`wildFrameXStmt_holds`), so `decidePolyN6` is correct unconditionally:

* **`mutationAcyclic_in_P_N6X_sharp`**: `cost ≤ 189168·10²³ (n + s + 3)^28`;
* **`mutationAcyclic_in_P_N6X`**: `cost ≤ (n + s + 3)^65`.
-/

namespace QuiverMutation.E2E.A

/-- **Theorem X′ holds** (`wild_frame_X`). -/
theorem wildFrameXStmt_holds : WildFrameXStmt := by
  intro n B hskew hup hconn hwild sd i0 L U hgram hU hcox hroots hgenL t ht htq β hβ rp rm hpmax hmmax hp0 hm0
  exact wild_frame_X hskew hup hconn hwild sd i0 hgram hU hcox hroots hgenL ht htq hβ hpmax hmmax hp0 hm0

end QuiverMutation.E2E.A

namespace QuiverMutation

/-- **Mutation-acyclicity is decidable in polynomial time at exponent 28** (`decidePolyN6`, Theorem X′
discharged): correct for every skew `B`, cost `≤ 189168·10²³ (n + s + 3)^28`. -/
theorem mutationAcyclic_in_P_N6X_sharp {n : ℕ} (B : Mat n) (hB : IsSkew B) :
    ((decidePolyN6 B).val = true ↔ MutationAcyclic B) ∧
      (decidePolyN6 B).cost ≤ 189168 * 10 ^ 23 * (n + Nat.size (maxAbs B) + 3) ^ 28 :=
  mutationAcyclic_in_P_N6_sharp_of_X E2E.A.wildFrameXStmt_holds B hB

/-- **As a single power**: `cost ≤ (n + s + 3)^65`. -/
theorem mutationAcyclic_in_P_N6X {n : ℕ} (B : Mat n) (hB : IsSkew B) :
    ((decidePolyN6 B).val = true ↔ MutationAcyclic B) ∧
      (decidePolyN6 B).cost ≤ (n + Nat.size (maxAbs B) + 3) ^ 65 :=
  mutationAcyclic_in_P_N6_of_X E2E.A.wildFrameXStmt_holds B hB

end QuiverMutation
