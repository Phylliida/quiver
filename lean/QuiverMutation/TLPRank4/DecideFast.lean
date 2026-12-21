import QuiverMutation.TLPRank4.Walk

/-!
# A rank-four test scanning few positions (TLP4, milestone M4)

[P10-PROOF, "Acceleration for words on two indices in arbitrary rank" ("For r = 2 the positive
recurrence is affine … To skip l steps add l(x-p) to both members of every pair"; "For r ≥ 3 … one can
simply iterate to the permanent positive interval") and "Full recognition on at most four
vertices"].

`tlpRank4Fast B o : Bool` is `tlpRank4Test` with a different finite check on the lines of central
weight `≥ 2`: instead of all positions `|t| ≤ N` (`N` linear in the entries), it walks both ways from
the start (`lwalk`), jumping over positive stretches when the weight is two, and stops as soon as both
exterior rows are stable; it tests the visited positions only. If a walk does not stop within its
fuel `walkFuel` (logarithmic in the entries), the old check `LineOK` is used, so correctness does not
depend on the fuel; the count of positions (`DecideFastCost.lean`) shows that this never happens.

* `allowed_iff_lineOKFast`, `allowed_iff_finCondFast`: the new checks are exact (four vertices).
* **`tlpRank4Fast_iff`**: `tlpRank4Fast B o = true ↔ TLP B o` (skew-symmetric, mutation-acyclic,
  `n ≤ 4`); `tlpRank4Fast_eq`: it agrees with `tlpRank4Test`.
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-- The size of the four exterior entries at the start of the line of `a, b`. -/
def rowSize (B : Mat n) (x y a b : Fin n) : ℕ :=
  (B x a).natAbs + (B b x).natAbs + (B y a).natAbs + (B b y).natAbs

/-- The number of states allowed to each walk (logarithmic in the entries). -/
def walkFuel (B : Mat n) (x y a b : Fin n) : ℕ := 2 * Nat.log 2 (rowSize B x y a b + 1) + 20

/-- The start of the line of `a, b`, with central formal degree `0`. -/
def startS (B : Mat n) (g : Fin n → Fin n → ℤ) (a b : Fin n) : WSt n :=
  ⟨B, cob g (ind b (-g a b)), a, b, 0⟩

/-- **The fast finite check for a pair `x, y` with complement `{a, b}`** (`0 ≤ B a b`). -/
def lineOKFast (B : Mat n) (g : Fin n → Fin n → ℤ) (x y a b : Fin n) : Bool :=
  if 2 ≤ B a b then
    match lwalk (decide (B a b = 2)) true x y (walkFuel B x y a b) (startS B g a b),
      lwalk (decide (B a b = 2)) false x y (walkFuel B x y a b) (startS B g a b) with
    | some l1, some l2 => (l1 ++ l2).all fun S => decide (PTest S.M S.G x y 0)
    | _, _ => decide (LineOK B g x y a b)
  else decide (LineOK B g x y a b)

/-- **The fast check is exact** (four vertices). -/
theorem allowed_iff_lineOKFast {B : Mat n} {g : Fin n → Fin n → ℤ} (hB : IsSkew B)
    (hMA : MutationAcyclic B) (hg : IsRef B g) {x y a b : Fin n} (hab : a ≠ b) (hxa : x ≠ a)
    (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) (hall : ∀ v, v = x ∨ v = y ∨ v = a ∨ v = b)
    (hr : 0 ≤ B a b) : Allowed B g x y 0 ↔ lineOKFast B g x y a b = true := by
  have slow := allowed_iff_lineOK hB hMA hg hab hxa hxb hya hyb hall hr
  unfold lineOKFast
  split_ifs with h2
  swap
  · rw [decide_eq_true_iff]; exact slow
  split
  swap
  · rw [decide_eq_true_iff]; exact slow
  rename_i l1 l2 e1 e2
  have ha0 : altc a b 0 = a := by simp [altc]
  have hb1 : altc a b 1 = b := by simp [altc]
  have hxc : ∀ t, x ≠ altc a b t := fun t => by
    rcases altc_mem a b t with h | h <;> rw [h] <;> assumption
  have hyc : ∀ t, y ≠ altc a b t := fun t => by
    rcases altc_mem a b t with h | h <;> rw [h] <;> assumption
  have hallL : ∀ t v, v ≠ x → v ≠ y → v = altc a b t ∨ v = altc a b (t + 1) := by
    intro t v h1 h2
    rcases hall v with e | e | e | e
    · exact absurd e h1
    · exact absurd e h2
    · exact altc_cover hab t (Or.inl e)
    · exact altc_cover hab t (Or.inr e)
  set g' := cob g (ind b (-g a b)) with hg'def
  have hg' : IsRef B g' := hg.cob _
  have hA : Allowed B g' x y 0 ↔ Allowed B g x y 0 := by
    rw [hg'def, Allowed_cob, ind_ne hxb, ind_ne hyb, sub_self, add_zero]
  have L := isLine_lineP hB hMA hg' hab
  have hr' : 0 < B a b := by omega
  have hR : ∀ t, (lineP B g' a b t).1 (altc a b t) (altc a b (t + 1)) = B a b := by
    intro t
    have := L.central_const t
    simp only at this; rw [this]; simp [lineP, fwdL, ha0, hb1]
  have h00 : (lineP B g' a b 0).2 (altc a b 0) (altc a b (0 + 1)) = 0 := by
    rw [show lineP B g' a b 0 = (B, g') by simp [lineP, fwdL], ha0, zero_add, hb1]
    show g a b + ind b (-g a b) b - ind b (-g a b) a = 0
    rw [ind_self, ind_ne hab]; ring
  have hG0 := L.central_deg hR hxc hr' h00
  have htwo : decide (B a b = 2) = true → B a b = 2 := fun h => of_decide_eq_true h
  have hS0 : WRel (fun t => (lineP B g' a b t).1) (fun t => (lineP B g' a b t).2) (altc a b)
      (startS B g a b) := by
    have e0 : lineP B g' a b 0 = (B, g') := by simp [lineP, fwdL]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show B = (lineP B g' a b 0).1; rw [e0]
    · show EqOnArr B (lineP B g' a b 0).2 g'; rw [e0]; exact EqOnArr.refl _ _
    · show a = altc a b 0; rw [ha0]
    · show b = altc a b (0 + 1); rw [zero_add, hb1]
  obtain ⟨f1, f2, f3⟩ := L.lwalk_fwd hG0 hR h2 htwo hxc hyc hallL _ _ _ e1 hS0
  obtain ⟨b1, b2, b3⟩ := L.lwalk_bwd hG0 hR h2 htwo hxc hyc hallL _ _ _ e2 hS0
  set W := ((l1 ++ l2).map WSt.t).toFinset with hW
  have h0 : (0 : ℤ) ∈ W := by
    rw [hW, List.mem_toFinset, List.mem_map]
    exact ⟨_, List.mem_append_left _ f2, rfl⟩
  have hgood : ∀ t, t ∉ W →
      GoodAt (fun t => (lineP B g' a b t).1) (altc a b) x y t ∧
        GoodAt (fun t => (lineP B g' a b t).1) (altc a b) x y (t - 1) := by
    intro t ht
    have hn : ∀ S ∈ l1 ++ l2, S.t ≠ t := fun S hS e => ht (by
      rw [hW, List.mem_toFinset, List.mem_map]; exact ⟨S, hS, e⟩)
    rcases lt_trichotomy t 0 with h | h | h
    · exact b3 t h (fun S hS => hn S (List.mem_append_right _ hS))
    · exact absurd (h ▸ h0) ht
    · exact f3 t h (fun S hS => hn S (List.mem_append_left _ hS))
  rw [← hA, allowed_iff_all_line hB hMA hg' hab hxa hxb hya hyb hall,
    L.window_good hG0 hR hxc hyc hallL hr' W h0 hgood 0, List.all_eq_true]
  have rel : ∀ S ∈ l1 ++ l2, WRel (fun t => (lineP B g' a b t).1) (fun t => (lineP B g' a b t).2)
      (altc a b) S := fun S hS => by
    rcases List.mem_append.1 hS with h | h
    · exact f1 S h
    · exact b1 S h
  have key : ∀ S ∈ l1 ++ l2, (PTest (lineP B g' a b S.t).1 (lineP B g' a b S.t).2 x y 0 ↔
      PTest S.M S.G x y 0) := by
    intro S hS
    obtain ⟨r1, r2, -, -⟩ := rel S hS
    simp only at r1 r2
    rw [← r1]
    exact r2.ptest_iff (by rw [r1]; exact (lineP_ok hB hMA hg' a b S.t).1)
  constructor
  · intro h S hS
    rw [decide_eq_true_iff, ← key S hS]
    exact h _ (by rw [hW, List.mem_toFinset, List.mem_map]; exact ⟨S, hS, rfl⟩)
  · intro h t ht
    rw [hW, List.mem_toFinset, List.mem_map] at ht
    obtain ⟨S, hS, rfl⟩ := ht
    exact (key S hS).2 (of_decide_eq_true (h S hS))

/-- **The fast finite condition for a pair.** -/
def FinCondFast (B : Mat n) (g : Fin n → Fin n → ℤ) (x y : Fin n) : Prop :=
  (∀ a b : Fin n, a ≠ b → a ≠ x → a ≠ y → b ≠ x → b ≠ y → 0 ≤ B a b →
    lineOKFast B g x y a b = true) ∧
  (∀ a : Fin n, a ≠ x → a ≠ y → (∀ v, v = x ∨ v = y ∨ v = a) →
    PTest B g x y 0 ∧ PTest (mutate a B) (fstep B a g) x y 0) ∧
  ((∀ v, v = x ∨ v = y) → PTest B g x y 0)

instance (B : Mat n) (g : Fin n → Fin n → ℤ) (x y : Fin n) : Decidable (FinCondFast B g x y) := by
  unfold FinCondFast
  haveI : ∀ a b : Fin n, Decidable (a ≠ b → a ≠ x → a ≠ y → b ≠ x → b ≠ y → 0 ≤ B a b →
      lineOKFast B g x y a b = true) := fun a b => inferInstance
  haveI : ∀ a : Fin n, Decidable (a ≠ x → a ≠ y → (∀ v, v = x ∨ v = y ∨ v = a) →
      PTest B g x y 0 ∧ PTest (mutate a B) (fstep B a g) x y 0) := fun a => by
    haveI : Decidable (∀ v : Fin n, v = x ∨ v = y ∨ v = a) := inferInstance
    infer_instance
  haveI : Decidable ((∀ v : Fin n, v = x ∨ v = y) → PTest B g x y 0) := inferInstance
  infer_instance

/-- The fast and the slow condition agree (four vertices, a reference in the totally proper
class). -/
theorem finCondFast_iff {B : Mat n} {g : Fin n → Fin n → ℤ} (hB : IsSkew B)
    (hMA : MutationAcyclic B) (hg : IsRef B g) (hn : n ≤ 4) {x y : Fin n} (hxy : x ≠ y) :
    FinCondFast B g x y ↔ FinCond B g x y := by
  obtain ⟨f, s, hfs⟩ := exists_cover hn hxy
  have hall4 : ∀ a b : Fin n, a ≠ b → a ≠ x → a ≠ y → b ≠ x → b ≠ y →
      ∀ v, v = x ∨ v = y ∨ v = a ∨ v = b := by
    intro a b hab hax hay hbx hby v
    by_cases h1 : v = x; · tauto
    by_cases h2 : v = y; · tauto
    have e1 := hfs v h1 h2; have e2 := hfs a hax hay; have e3 := hfs b hbx hby
    rcases e1 with rfl | rfl <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3 <;>
      first | exact Or.inr (Or.inr (Or.inl e2.symm)) | exact Or.inr (Or.inr (Or.inr e3.symm)) |
        exact absurd (e2.trans e3.symm) hab
  unfold FinCondFast FinCond
  refine and_congr ?_ Iff.rfl
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun hab =>
    forall_congr' fun hax => forall_congr' fun hay => forall_congr' fun hbx =>
      forall_congr' fun hby => forall_congr' fun hr => ?_
  rw [← allowed_iff_lineOKFast hB hMA hg hab hax.symm hbx.symm hay.symm hby.symm
    (hall4 a b hab hax hay hbx hby) hr,
    allowed_iff_lineOK hB hMA hg hab hax.symm hbx.symm hay.symm hby.symm
    (hall4 a b hab hax hay hbx hby) hr]

/-- **The fast recognition test** for at most four vertices. -/
def tlpRank4Fast (B : Mat n) (o : Equiv.Perm (Fin n)) : Bool :=
  decide (InLambda B o ∧ ∀ i j : Fin n, i ≠ j → FinCondFast B (cutDeg o) i j)

/-- **The fast test agrees with `tlpRank4Test`** (`n ≤ 4`, mutation-acyclic). -/
theorem tlpRank4Fast_eq {B : Mat n} (hB : IsSkew B) (hMA : MutationAcyclic B) (hn : n ≤ 4)
    (o : Equiv.Perm (Fin n)) : tlpRank4Fast B o = tlpRank4Test B o := by
  unfold tlpRank4Fast tlpRank4Test
  by_cases hΛ : InLambda B o
  · have hg := isRef_cutDeg (totallyProper_of_inLambda hB hMA hΛ)
    congr 1
    exact propext (and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun j =>
      forall_congr' fun hij => finCondFast_iff hB hMA hg hn hij))
  · simp [hΛ]

/-- **The fast test decides TLP** (`n ≤ 4`, mutation-acyclic) [P10-PROOF, "Full recognition on at
most four vertices", Theorem, with the acceleration of "Acceleration for words on two indices in
arbitrary rank"; P10-RESULTS item 7]. -/
theorem tlpRank4Fast_iff {B : Mat n} (hB : IsSkew B) (hMA : MutationAcyclic B) (hn : n ≤ 4)
    (o : Equiv.Perm (Fin n)) : tlpRank4Fast B o = true ↔ TLP B o := by
  rw [tlpRank4Fast_eq hB hMA hn, tlpRank4Test_iff hB hMA hn]

end QuiverMutation.TLP
