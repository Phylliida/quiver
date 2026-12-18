import QuiverMutation.Plane.Free.ScalarSeven
/-! Sum the scalar **descent** account over the components actually visited.
We keep the exact front end, sign gate, finite branch and final verdict.
Their separate bit costs are in `projected_in_P`; this counter does not
count preprocessing or the semidefinite game. -/
namespace QuiverMutation.Plane.Free.Scalar
open Matrix Bit Costed Laurent Dyadic Frames
variable {n l : ℕ} {B : Mat n} {o : Equiv.Perm (Fin n)} {a : Fin n} {m : Meter}

def trial (m : Meter) (B : Mat n) (o : Equiv.Perm (Fin n)) (a : Fin n) (f : Poly) : Costed Bool :=
  let U := companionAt B o
  match (gate m (prepare m U).val a f).val with
  | none => pure false
  | some z => do
    let out ← reduce z (companion_isUnitri _)
    pure (match out with
      | none => false
      | some V => isConnectedB (V+Vᵀ))

lemma trial_spec (f : Poly) :
    (trial m B o a f).val = (Free.trial m B o a f).val ∧
    (trial m B o a f).cost ≤ allowed n (maxAbs B).size := by
  rw [trial,trial_eq,scan,val_bind,val_bind]
  cases (gate m (prepare m (companionAt B o)).val a f).val with
  | none => exact ⟨rfl,Nat.zero_le _⟩
  | some z =>
    obtain ⟨v,c⟩ := descent_seven (B:=B) (o:=o) z (companion_isUnitri _)
    simp only [Start.run,val_bind,cost_bind,val_pure,cost_pure,Nat.add_zero,v]
    exact ⟨rfl,c⟩

def part : {n : ℕ} → Mat n → Costed Bool
  | 0, _ => pure true
  | l+1, B =>
    if isAcyclicB B then pure true else
      match branch (sym B) with
      | .wild =>
        match orderP B 0 with
        | none => pure false
        | some o => trial (meter (l+1) (maxAbs B).size) B o 0 (Laurent.char B)
      | .regular v => pure (FreeGame.oneGameC B (v.getD 0)).val
      | .excess => pure false

lemma part_spec (B : Mat n) :
    (part B).val = (Free.part meter B).val ∧ (part B).cost ≤ allowed n (maxAbs B).size := by
  cases n with
  | zero => exact ⟨rfl,Nat.zero_le _⟩
  | succ l =>
    rw [part,Free.part,component_val,indefinite_val]
    split
    · exact ⟨rfl,Nat.zero_le _⟩
    cases branch (sym B) with
    | wild =>
      cases orderP B 0 with
      | none => exact ⟨rfl,Nat.zero_le _⟩
      | some o => exact trial_spec _
    | _ => exact ⟨rfl,Nat.zero_le _⟩

def descents : (n : ℕ) → Mat n → Costed Bool
  | 0, _ => pure true
  | l+1, B => do
    let S := Comp.closure B 0
    let y ← part (Comp.subM B S)
    if y then descents _ (Comp.subM B Sᶜ) else pure false
termination_by n => n
decreasing_by exact Comp.length_compl_lt B

lemma add_bound {b c s t w : ℕ} (r : b+c = n) (le : s ≤ w) (lt : t ≤ w) :
    allowed b s + allowed c t ≤ allowed n w := by
  subst n
  unfold allowed
  calc _ ≤ 20000*b^7*(w+1) + 20000*c^7*(w+1) := by gcongr
       _ ≤ 20000*(b*(b+c)^6)*(w+1) + 20000*(c*(b+c)^6)*(w+1) := by
         rw [pow_succ' b 6,pow_succ' c 6];gcongr <;> omega
       _ = _ := by ring

theorem descents_spec (n : ℕ) (B : Mat n) :
    (descents n B).val = (projectedC B).val ∧ (descents n B).cost ≤ allowed n (maxAbs B).size := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [descents,projectedC,Free.components,allowed]
    | succ l =>
      let S := Comp.closure B 0
      have size : (Comp.vlist S).length + (Comp.vlist Sᶜ).length = l+1 := by
        rw [Comp.length_vlist,Comp.length_vlist,Finset.card_compl,Fintype.card_fin]
        exact Nat.add_sub_of_le (show S.card ≤ l+1 by simpa using Finset.card_le_univ S)
      have le (T : Finset (Fin (l+1))) := Nat.size_le_size (Comp.maxAbs_subM_le B T)
      obtain ⟨e,h⟩ := part_spec (Comp.subM B S)
      obtain ⟨e',h'⟩ := ih _ (Comp.length_compl_lt B) (Comp.subM B Sᶜ)
      have paid := (Nat.add_le_add h h').trans (add_bound size (le S) (le Sᶜ))
      rw [descents,projectedC,Free.components]
      unfold S at e e' paid
      simp only [val_bind,cost_bind,table_eq,e]
      split
      · exact ⟨e',paid⟩
      · exact ⟨rfl,(Nat.add_le_add_left (Nat.zero_le _) _).trans paid⟩

/-- Same verdict, summing all indefinite descents, not a bit-cost bound. -/
theorem all_descents_seven (hb : IsSkew B) :
    ((descents n B).val = true ↔ MutationAcyclic B) ∧
    (descents n B).cost ≤ 20000*n^7*((maxAbs B).size+1) := by
  obtain ⟨eq,h⟩ := descents_spec n B
  exact ⟨eq ▸ projectedC_iff hb,h⟩
end QuiverMutation.Plane.Free.Scalar
