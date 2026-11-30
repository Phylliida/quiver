import QuiverMutation.Wide.TheoremW
import QuiverMutation.ST.Braid
import QuiverMutation.UserImpl.AdjModel

/-!
# S0: visited families of a run ending obtuse are exceptional sequences of modules

`docs/lean-ug/ROUTE-A-WIDE-SUBCATEGORIES.md` §0 (S0), proved backward along the run (no
`speyerThomas'` needed). Let `U` be unitriangular and let the adjacent program reach a visited family
`CT` that is obtuse with unitriangular Gram matrix and positive heights.

* `sliceB U CT`: the slice quiver `Q_Σ`, with `companion (sliceB U CT) = gram U CT`
  (`companion_sliceB`); it is skew and upper labelled. `M = colMat CT` transports `Q_Σ`-classes to
  `ℤⁿ`: `Mᵀ U M = companion B_Σ`, `Mᵀ (U + Uᵀ) M = cartan B_Σ`.
* `IsExcSeq.comp_perm`: an exceptional sequence stays exceptional under a reordering that keeps the
  Euler Gram matrix unitriangular (`χ = 0` and at most one of `Hom`, `Ext¹` nonzero).
* `liftP_of_astep`: one step of the run lifts backward: a braid move inverse to the Hurwitz move of
  the step, followed by the reordering (signs are tracked with `SignEq`).
* **`visited_lift`** (S0): every visited family `C` is `C a = M [E a]` for an exceptional sequence of
  modules `E` over `k Q_Σ` (signs fixed by the nonnegative heights of visited families).
-/

namespace QuiverMutation.ST

open Matrix QuiverMutation.UserImpl QuiverMutation.AdjDescent

variable {n : ℕ}

/-! ### The slice quiver -/

/-- The exchange matrix of the slice quiver of a family `Γ`: `companion (sliceB U Γ) = gram U Γ`
when `gram U Γ` is unitriangular. -/
def sliceB (U : Mat n) (Γ : Fin n → Vec n) : Mat n := fun a b =>
  if a < b then -bil U (Γ a) (Γ b) else if b < a then bil U (Γ b) (Γ a) else 0

lemma sliceB_skew (U : Mat n) (Γ : Fin n → Vec n) : IsSkew (sliceB U Γ) := by
  intro a b
  simp only [sliceB]
  rcases lt_trichotomy a b with h | rfl | h
  · rw [if_neg (not_lt.2 h.le), if_pos h, if_pos h, neg_neg]
  · simp
  · rw [if_pos h, if_neg (not_lt.2 h.le), if_pos h]

lemma sliceB_upper (U : Mat n) {Γ : Fin n → Vec n} (hob : ∀ a b, a < b → bil U (Γ a) (Γ b) ≤ 0) :
    UpperLabelled (sliceB U Γ) := by
  intro a b h
  simp only [sliceB, if_pos h]
  linarith [hob a b h]

lemma companion_sliceB (U : Mat n) {Γ : Fin n → Vec n} (hg : IsUnitri (gram U Γ)) :
    companion (sliceB U Γ) = gram U Γ := by
  ext a b
  simp only [companion, sliceB, gram, of_apply]
  rcases lt_trichotomy a b with h | rfl | h
  · rw [if_neg h.ne, if_pos h, if_pos h, neg_neg]
  · rw [if_pos rfl]
    have := hg.diag a
    simp only [gram, of_apply] at this
    exact this.symm
  · rw [if_neg h.ne', if_neg (not_lt.2 h.le)]
    have := hg.lower a b h
    simp only [gram, of_apply] at this
    exact this.symm

lemma colMat_gram (U : Mat n) (Γ : Fin n → Vec n) : (colMat Γ)ᵀ * U * colMat Γ = gram U Γ := by
  ext a b
  rw [transpose_colMat_mul_mul_apply]
  rfl

lemma cartan_sliceB (U : Mat n) {Γ : Fin n → Vec n} (hg : IsUnitri (gram U Γ))
    (hob : ∀ a b, a < b → bil U (Γ a) (Γ b) ≤ 0) :
    cartan (sliceB U Γ) = (colMat Γ)ᵀ * (U + Uᵀ) * colMat Γ := by
  rw [cartan_eq_companion_add (sliceB_skew U Γ) (sliceB_upper U hob), companion_sliceB U hg,
    ← colMat_gram, Matrix.mul_add, Matrix.add_mul, transpose_mul, transpose_mul, transpose_transpose]
  try simp only [Matrix.mul_assoc]

/-! ### Hurwitz moves, transport and signs -/

lemma hurwitz_mulVec (S P : Mat n) {m : ℕ} (g : Bool × ℕ) (v : Fin m → Vec n) :
    hurwitz S g (fun a => P *ᵥ v a) = fun a => P *ᵥ hurwitz (Pᵀ * S * P) g v a := by
  funext a
  obtain ⟨b, i⟩ := g
  simp only [hurwitz]
  split_ifs <;> first
    | rfl
    | rw [mulVec_mulVec, reflMat_mul_transport, ← mulVec_mulVec]

theorem signEq_ofFn_iff : ∀ {m : ℕ} {x y : Fin m → Vec n},
    SignEq (List.ofFn x) (List.ofFn y) ↔ ∀ a, y a = x a ∨ y a = -x a := by
  intro m
  induction m with
  | zero =>
    intro x y
    simp only [List.ofFn_zero, IsEmpty.forall_iff, iff_true]
    exact List.Forall₂.nil
  | succ m ih =>
    intro x y
    rw [List.ofFn_succ, List.ofFn_succ, SignEq, List.forall₂_cons, Fin.forall_fin_succ]
    exact and_congr Iff.rfl ih

lemma pm_of_eq_or {x y : Vec n} (h : x = y ∨ x = -y) : y = x ∨ y = -x := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (neg_neg _).symm

lemma bil_eq_zero_of_pm {S : Mat n} {x x' y y' : Vec n} (hx : x' = x ∨ x' = -x)
    (hy : y' = y ∨ y' = -y) (h : bil S x y = 0) : bil S x' y' = 0 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp [bil_neg_left, bil_neg_right, h]

lemma SRep.dimv_pm_cls {k : Type} [Field k] {B0 : Mat n} (A : SRep k B0) :
    A.X.dimv = A.cls ∨ A.X.dimv = -A.cls := by
  rcases neg_one_pow_eq_or ℤ A.s.natAbs with h | h <;> simp [SRep.cls, h]

/-! ### Reordering exceptional sequences -/

/-- An exceptional sequence stays exceptional under a reordering that keeps the Euler Gram matrix
upper unitriangular. -/
theorem IsExcSeq.comp_perm {k : Type} [Field k] {B0 : Mat n} (hskew : IsSkew B0)
    (hup : UpperLabelled B0) {m : ℕ} {E : Fin m → SRep k B0} (hE : IsExcSeq E)
    (τ : Equiv.Perm (Fin m))
    (h : ∀ a b, b < a → bil (companion B0) (E (τ a)).X.dimv (E (τ b)).X.dimv = 0) :
    IsExcSeq (E ∘ τ) := by
  refine ⟨fun a => hE.1 _, fun a b hab => ?_⟩
  rcases lt_or_gt_of_ne (τ.injective.ne hab.ne) with h1 | h1
  · exact hE.2 _ _ h1
  · have he := euler hskew hup (E (τ b)).X (E (τ a)).X
    rw [h b a hab] at he
    rcases hom_eq_zero_or_ext_eq_zero (hE.1 (τ b)) (hE.1 (τ a)) (hE.2 (τ b) (τ a) h1) with h0 | h0
    · exact ⟨h0, by simp only [Function.comp_apply]; omega⟩
    · exact ⟨by simp only [Function.comp_apply]; omega, h0⟩

/-! ### Lifting the run backward -/

section Lift

variable {k : Type} [Field k] (U : Mat n) (ψ : Fin n → ℝ) (Bs M : Mat n)

/-- The lifting property: `D a = ± M [E a]` for an exceptional sequence `E` over `k Q_Bs`. -/
def LiftP (D : Fin n → Vec n) : Prop :=
  ∃ E : Fin n → SRep k Bs, IsExcSeq E ∧ SignEq (List.ofFn D) (List.ofFn fun a => M *ᵥ (E a).cls)

variable {U ψ Bs M} (hskew : IsSkew Bs) (hup : UpperLabelled Bs)
  (hcomp : Mᵀ * U * M = companion Bs) (hcart : cartan Bs = Mᵀ * (U + Uᵀ) * M)
include hskew hup hcomp hcart

/-- Undo one Hurwitz move on lifted families: if `D' ~ σ(D ∘ π)` (signs) and `D'` lifts, then `D`
lifts. `b` is the direction of the move; the braid letter `(!b, p)` undoes it. -/
lemma liftP_of_hurwitz {D D' : Fin n → Vec n} (hD : IsUnitri (gram U D)) (π : Equiv.Perm (Fin n))
    (hπ : IsUnitri (gram U (D ∘ π))) (b : Bool) {p : ℕ}
    (hD' : SignEq (List.ofFn (hurwitz (U + Uᵀ) (b, p) (D ∘ π))) (List.ofFn D'))
    (hP : LiftP (k := k) Bs M D') : LiftP (k := k) Bs M D := by
  obtain ⟨E', hE', h2⟩ := hP
  set S := U + Uᵀ
  have hnorm : Norm2 S (List.ofFn (D ∘ π)) := by
    intro x hx
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hx
    have := hπ.diag a
    simp only [gram, of_apply, Function.comp_apply] at this ⊢
    simp only [S, bil, add_mulVec, dotProduct_add, Matrix.mulVec_transpose, dotProduct_comm _
      (vecMul _ _), ← dotProduct_mulVec]
    unfold bil at this
    rw [this]
    rfl
  have h3 : hurL S (!b, p) (List.ofFn (hurwitz S (b, p) (D ∘ π))) = List.ofFn (D ∘ π) := by
    rw [ofFn_hurwitz]
    exact hurL_inv b p hnorm
  set F0 := ST.braidAct (!b, p) E'
  have h4 : List.ofFn (fun a => M *ᵥ (F0 a).cls) =
      hurL S (!b, p) (List.ofFn fun a => M *ᵥ (E' a).cls) := by
    rw [← ofFn_hurwitz, hurwitz_mulVec, ← hcart]
    congr 1
    funext a
    rw [cls_braidAct hskew hup hE']
  have h5 : SignEq (List.ofFn (D ∘ π)) (List.ofFn fun a => M *ᵥ (F0 a).cls) := by
    rw [h4, ← h3]
    exact (hD'.trans h2).hurL (!b, p)
  have h6 := signEq_ofFn_iff.1 h5
  have h7 : ∀ c, M *ᵥ (F0 (π.symm c)).cls = D c ∨ M *ᵥ (F0 (π.symm c)).cls = -D c := by
    intro c
    have := h6 (π.symm c)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using this
  have h8 : ∀ c, M *ᵥ (F0 (π.symm c)).X.dimv = D c ∨ M *ᵥ (F0 (π.symm c)).X.dimv = -D c := by
    intro c
    rcases SRep.dimv_pm_cls (F0 (π.symm c)) with e | e <;> rw [e] <;>
      rcases h7 c with h | h <;> simp [mulVec_neg, h]
  refine ⟨F0 ∘ π.symm, ?_, signEq_ofFn_iff.2 fun c => h7 c⟩
  refine (hE'.braidAct _).comp_perm hskew hup π.symm fun a c hca => ?_
  have hz : bil U (D a) (D c) = 0 := by
    have := hD.lower a c hca
    simpa only [gram, of_apply] using this
  rw [← hcomp, ← bil_mulVec_mulVec]
  exact bil_eq_zero_of_pm (h8 a) (h8 c) hz

/-- **One step of the run lifts backward.** -/
theorem liftP_of_astep {D D' : Fin n → Vec n} (hD : IsUnitri (gram U D)) (hs : AStep U ψ D D')
    (hP : LiftP (k := k) Bs M D') : LiftP (k := k) Bs M D := by
  cases hs with
  | fwd π hπ p hp _ _ =>
    refine liftP_of_hurwitz hskew hup hcomp hcart hD π hπ true (p := p)
      (signEq_ofFn_iff.2 fun a => ?_) hP
    by_cases ha : a = ⟨p, by omega⟩
    · subst ha
      rw [Function.update_self, normPos]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rw [Function.update_of_ne ha]
      exact Or.inl rfl
  | bwd π hπ p hp _ _ =>
    refine liftP_of_hurwitz hskew hup hcomp hcart hD π hπ false (p := p)
      (signEq_ofFn_iff.2 fun a => ?_) hP
    by_cases ha : a = ⟨p + 1, hp⟩
    · subst ha
      rw [Function.update_self, normPos]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rw [Function.update_of_ne ha]
      exact Or.inl rfl

end Lift

/-! ### The run reaches its obtuse end -/

lemma adjIter_add (U : Mat n) (ψ : Fin n → ℝ) :
    ∀ a b X, adjIter U ψ (a + b) X = (adjIter U ψ a X).bind (adjIter U ψ b)
  | 0, b, X => by simp [adjIter]
  | a + 1, b, X => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [adjIter, Option.bind_assoc]
    congr 1
    funext r
    exact adjIter_add U ψ a b r.2

lemma adjStep_eq_none_of_obtuse {U : Mat n} {ψ : Fin n → ℝ} {CT : Fin n → Vec n}
    (hgT : IsUnitri (gram U CT)) (hobT : ∀ a b, a < b → bil U (CT a) (CT b) ≤ 0) :
    adjStep U ψ CT = none := by
  refine (adjStep_none_iff hgT).2 fun Γ' hs => ?_
  have key : ∀ (π : Equiv.Perm (Fin n)) (p : ℕ) (hp : p + 1 < n),
      ¬ 0 < bil U (CT (π ⟨p, by omega⟩)) (CT (π ⟨p + 1, hp⟩)) := by
    intro π p hp hα
    have hne : π ⟨p, by omega⟩ ≠ π ⟨p + 1, hp⟩ :=
      π.injective.ne (fun e => by simp [Fin.ext_iff] at e)
    rcases lt_or_gt_of_ne hne with h | h
    · linarith [hobT _ _ h]
    · have := hgT.lower _ _ h
      simp only [gram, of_apply] at this
      omega
  cases hs with
  | fwd π _ p hp hα _ => exact key π p hp hα
  | bwd π _ p hp hα _ => exact key π p hp hα

lemma Visited.adjIter_one {U : Mat n} {ψ : Fin n → ℝ} {D : Fin n → Vec n} (hD : Visited U ψ D)
    {r : (Fin n × Fin n) × (Fin n → Vec n)} (hr : adjStep U ψ D = some r) : Visited U ψ r.2 := by
  obtain ⟨j, hj⟩ := hD
  refine ⟨j + 1, ?_⟩
  rw [adjIter_add, hj]
  simp [adjIter, hr]

/-! ### S0 -/

/-- **S0**: in a run that reaches an obtuse visited family `CT` with unitriangular Gram matrix and
positive heights, every visited family `C` is the image under `M = colMat CT` of the classes of an
exceptional sequence of modules over the slice quiver `sliceB U CT` (any field `k`). -/
theorem visited_lift (k : Type) [Field k] {U : Mat n} (hU : IsUnitri U) {ψ : Fin n → ℝ}
    {C CT : Fin n → Vec n} (hv : Visited U ψ C) (hvT : Visited U ψ CT)
    (hgT : IsUnitri (gram U CT)) (hobT : ∀ a b, a < b → bil U (CT a) (CT b) ≤ 0)
    (hposT : ∀ a, 0 < ev ψ (CT a)) :
    ∃ E : Fin n → Rep k (sliceB U CT), IsExcSeq (fun a => (⟨E a, 0⟩ : SRep k (sliceB U CT))) ∧
      ∀ a, C a = colMat CT *ᵥ (E a).dimv := by
  set Bs := sliceB U CT
  set M := colMat CT
  have hskew := sliceB_skew U CT
  have hup := sliceB_upper U hobT
  have hcomp : Mᵀ * U * M = companion Bs := by rw [companion_sliceB U hgT, colMat_gram]
  have hcart := cartan_sliceB U hgT hobT
  -- the family `C` reaches `CT`
  have hnone := adjStep_eq_none_of_obtuse (ψ := ψ) hgT hobT
  obtain ⟨j, hj⟩ : ∃ j, adjIter U ψ j C = some CT := by
    obtain ⟨k1, hk1⟩ := hv
    obtain ⟨K, hK⟩ := hvT
    rcases le_or_gt k1 K with h | h
    · refine ⟨K - k1, ?_⟩
      have := adjIter_add U ψ k1 (K - k1) (initFamily ψ)
      rw [Nat.add_sub_cancel' h, hk1, hK] at this
      simpa using this.symm
    · exfalso
      obtain ⟨d, hd⟩ : ∃ d, k1 = K + (d + 1) := ⟨k1 - K - 1, by omega⟩
      have := adjIter_add U ψ K (d + 1) (initFamily ψ)
      rw [← hd, hk1, hK] at this
      simp [adjIter, hnone] at this
  -- backward induction along the run
  have hbase : LiftP (k := k) Bs M CT := by
    refine ⟨baseNC, isExcSeq_baseNC hskew hup, signEq_ofFn_iff.2 fun a => Or.inl ?_⟩
    rw [baseNC_cls, colMat_mulVec_simple]
  have key : ∀ j D, Visited U ψ D → adjIter U ψ j D = some CT → LiftP (k := k) Bs M D := by
    intro j
    induction j with
    | zero =>
      intro D _ hD
      simp only [adjIter, Option.some.injEq] at hD
      rw [hD]
      exact hbase
    | succ j ih =>
      intro D hDv hD
      simp only [adjIter] at hD
      obtain ⟨r, hr, hrj⟩ := Option.bind_eq_some_iff.1 hD
      exact liftP_of_astep hskew hup hcomp hcart (Visited.reach hU hDv).2
        (adjStep_astep (Visited.reach hU hDv).2 hr) (ih r.2 (Visited.adjIter_one hDv hr) hrj)
  obtain ⟨E, hE, hsign⟩ := key j C hv hj
  have hsign' := signEq_ofFn_iff.1 hsign
  refine ⟨fun a => (E a).X, hE.of_X_eq fun _ => rfl, fun a => ?_⟩
  -- fix the sign by heights
  have hpos : 0 < ev ψ (M *ᵥ (E a).X.dimv) := by
    have hev : ev ψ (M *ᵥ (E a).X.dimv) = ∑ b, ((E a).X.dimv b : ℝ) * ev ψ (CT b) := by
      simp only [ev, M, colMat, mulVec, dotProduct, of_apply, Int.cast_sum, Int.cast_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hev]
    have hne := (hE.1 a).dimv_ne_zero
    obtain ⟨b, hb⟩ : ∃ b, (E a).X.dimv b ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (funext hcon)
    have hnn : ∀ c, (0 : ℝ) ≤ ((E a).X.dimv c : ℝ) := fun c => by
      simp only [Rep.dimv]
      positivity
    refine Finset.sum_pos' (fun c _ => mul_nonneg (hnn c) (hposT c).le) ⟨b, Finset.mem_univ _, ?_⟩
    refine mul_pos (lt_of_le_of_ne (hnn b) ?_) (hposT b)
    exact_mod_cast hb.symm
  have hC0 : 0 ≤ ev ψ (C a) := (Visited.heightInv hv a).1
  have hD : M *ᵥ (E a).X.dimv = C a ∨ M *ᵥ (E a).X.dimv = -C a := by
    rcases SRep.dimv_pm_cls (E a) with e | e <;> rw [e] <;> rcases hsign' a with h | h <;>
      simp [mulVec_neg, h]
  rcases hD with h | h
  · exact h.symm
  · exfalso
    rw [h, ev_neg] at hpos
    linarith

end QuiverMutation.ST
