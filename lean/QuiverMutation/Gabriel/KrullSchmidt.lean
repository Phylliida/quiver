import QuiverMutation.Gabriel.Fitting

/-!
# Krull–Schmidt for representations: existence of decompositions (GAB, S1b)

* `zeroRep`, `sumList L = L₁ ⊕ (L₂ ⊕ (⋯ ⊕ 0))`, and the isomorphisms `RepIso.sumCongr`, `sumAssoc`,
  `zeroSum`, `sumList_append`;
* `exists_decomp`: every finite-dimensional representation is isomorphic to a finite direct sum of
  indecomposable representations (induction on the total dimension).
-/

namespace QuiverMutation.Gabriel

open Module ST

variable {n : ℕ} {k : Type} [Field k] {B0 : Mat n}

variable (k B0) in
/-- The zero representation. -/
def zeroRep : Rep k B0 where
  V _ := Fin 0 → k
  arr _ _ _ := 0

lemma zeroRep_isZero : (zeroRep k B0).IsZero := by
  funext i; simp [Rep.dimv, zeroRep]

/-- `X₁ ⊕ (X₂ ⊕ (⋯ ⊕ 0))`. -/
def sumList : List (Rep k B0) → Rep k B0
  | [] => zeroRep k B0
  | X :: L => X.sum (sumList L)

/-- Total dimension. -/
noncomputable def totDim (V : Rep k B0) : ℕ := ∑ i, finrank k (V.V i)

lemma totDim_eq_zero_iff (V : Rep k B0) : totDim V = 0 ↔ V.IsZero := by
  rw [totDim, Finset.sum_eq_zero_iff]
  constructor
  · intro h; funext i; simp [Rep.dimv, h i (Finset.mem_univ i)]
  · intro h i _
    have := congrFun h i
    simp only [Rep.dimv, Pi.zero_apply, Nat.cast_eq_zero] at this
    exact this

lemma totDim_of_iso {V W : Rep k B0} (φ : RepIso V W) : totDim V = totDim W := by
  unfold totDim
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (φ.e i).finrank_eq

lemma totDim_sum (X Y : Rep k B0) : totDim (X.sum Y) = totDim X + totDim Y := by
  unfold totDim
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Module.finrank_prod

/-! ### Isomorphisms of direct sums -/

/-- `X ≅ X'`, `Y ≅ Y'` ⇒ `X ⊕ Y ≅ X' ⊕ Y'`. -/
def RepIso.sumCongr {X X' Y Y' : Rep k B0} (φ : RepIso X X') (ψ : RepIso Y Y') :
    RepIso (X.sum Y) (X'.sum Y') where
  e i := (φ.e i).prodCongr (ψ.e i)
  comm i j a x := by
    obtain ⟨x1, x2⟩ := x
    change (X'.arr i j a (φ.e i x1), Y'.arr i j a (ψ.e i x2)) = (φ.e j (X.arr i j a x1), ψ.e j (Y.arr i j a x2))
    rw [φ.comm, ψ.comm]

/-- `(X ⊕ Y) ⊕ Z ≅ X ⊕ (Y ⊕ Z)`. -/
def RepIso.sumAssoc (X Y Z : Rep k B0) : RepIso ((X.sum Y).sum Z) (X.sum (Y.sum Z)) where
  e i := LinearEquiv.prodAssoc k (X.V i) (Y.V i) (Z.V i)
  comm _ _ _ x := by obtain ⟨⟨_, _⟩, _⟩ := x; rfl

/-- `0 ⊕ X ≅ X`. -/
def RepIso.zeroSum (X : Rep k B0) : RepIso ((zeroRep k B0).sum X) X where
  e i :=
    { toFun := fun p => p.2
      invFun := fun x => (0, x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun p => by
        obtain ⟨z, x⟩ := p
        have : z = 0 := funext fun c => c.elim0
        subst this; rfl
      right_inv := fun _ => rfl }
  comm _ _ _ x := by obtain ⟨_, _⟩ := x; rfl

/-- `X ⊕ 0 ≅ X`. -/
def RepIso.sumZero (X : Rep k B0) : RepIso (X.sum (zeroRep k B0)) X where
  e i :=
    { toFun := fun p => p.1
      invFun := fun x => (x, 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun p => by
        obtain ⟨x, z⟩ := p
        have : z = 0 := funext fun c => c.elim0
        subst this; rfl
      right_inv := fun _ => rfl }
  comm _ _ _ x := by obtain ⟨_, _⟩ := x; rfl

/-- A zero representation is isomorphic to `zeroRep`. -/
noncomputable def RepIso.ofIsZero {X : Rep k B0} (h : X.IsZero) : RepIso X (zeroRep k B0) where
  e i := LinearEquiv.ofFinrankEq _ _ (by
    have := congrFun h i
    simp only [Rep.dimv, Pi.zero_apply, Nat.cast_eq_zero] at this
    rw [this]; simp [zeroRep])
  comm _ _ _ x := funext fun c => c.elim0

/-- `sumList (L₁ ++ L₂) ≅ sumList L₁ ⊕ sumList L₂`. -/
def sumList_append : ∀ L₁ L₂ : List (Rep k B0),
    RepIso (sumList (L₁ ++ L₂)) ((sumList L₁).sum (sumList L₂))
  | [], L₂ => (RepIso.zeroSum (sumList L₂)).symm
  | X :: L₁, L₂ =>
    ((RepIso.sumCongr (RepIso.refl X) (sumList_append L₁ L₂)).trans
      (RepIso.sumAssoc X (sumList L₁) (sumList L₂)).symm)

/-! ### Existence -/

lemma exists_split_of_not_indec {V : Rep k B0} (h0 : ¬ V.IsZero) (h : ¬ IsIndec V) :
    ∃ X Y : Rep k B0, ¬ X.IsZero ∧ ¬ Y.IsZero ∧ Nonempty (RepIso V (X.sum Y)) := by
  unfold IsIndec at h
  push Not at h
  obtain ⟨X, Y, φ, hX, hY⟩ := h h0
  exact ⟨X, Y, hX, hY, ⟨φ⟩⟩

/-- **Krull–Schmidt, existence**: every representation is a finite direct sum of indecomposables. -/
theorem exists_decomp : ∀ (N : ℕ) (V : Rep k B0), totDim V = N →
    ∃ L : List (Rep k B0), (∀ W ∈ L, IsIndec W) ∧ Nonempty (RepIso V (sumList L)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro V hN
  by_cases h0 : V.IsZero
  · exact ⟨[], by simp, ⟨RepIso.ofIsZero h0⟩⟩
  by_cases hI : IsIndec V
  · exact ⟨[V], by simpa using hI, ⟨(RepIso.sumZero V).symm⟩⟩
  obtain ⟨X, Y, hX, hY, ⟨φ⟩⟩ := exists_split_of_not_indec h0 hI
  have htot : totDim V = totDim X + totDim Y := by rw [totDim_of_iso φ, totDim_sum]
  have hXp : 0 < totDim X := Nat.pos_of_ne_zero fun h => hX ((totDim_eq_zero_iff X).1 h)
  have hYp : 0 < totDim Y := Nat.pos_of_ne_zero fun h => hY ((totDim_eq_zero_iff Y).1 h)
  obtain ⟨L₁, h₁, ⟨φ₁⟩⟩ := ih (totDim X) (by omega) X rfl
  obtain ⟨L₂, h₂, ⟨φ₂⟩⟩ := ih (totDim Y) (by omega) Y rfl
  refine ⟨L₁ ++ L₂, fun W hW => ?_, ⟨(φ.trans (RepIso.sumCongr φ₁ φ₂)).trans (sumList_append L₁ L₂).symm⟩⟩
  rcases List.mem_append.1 hW with h | h
  · exact h₁ W h
  · exact h₂ W h

end QuiverMutation.Gabriel
