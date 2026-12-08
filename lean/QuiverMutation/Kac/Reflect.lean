import QuiverMutation.Kac.Count
import QuiverMutation.Gabriel.ReflBij
import QuiverMutation.Gabriel.KacRoots

/-!
# Kac's theorem: the generalized Cartan matrix of a quiver, reorientation, and reflections of counts

* `gcm B0`: the symmetric generalized Cartan matrix of the underlying graph (`2` on the diagonal,
  `−#edges` off it); `isCartanLike_gcm`, `gcm_congr` (depends only on the graph).
* `reflVec_eq_r`: at a sink `v`, the BGP reflection of dimension vectors is the simple reflection `r_v`.
* `sinkAt`/`srcAt`: reorientations making `v` a sink/source, with `IsSinkRefl v (sinkAt B v) (srcAt B v)`.
* `PhiN k B0 α N`: there are `N` pairwise non-isomorphic indecomposables of dimension `α`;
  `phiN_reflect`: `PhiN` is invariant under admissible BGP reflections.
* `suppConn_of_indec`: indecomposables have connected support.
-/

namespace QuiverMutation.KacThm

open Module ST Gabriel Matrix Kac

variable {n : ℕ}

/-- The symmetric generalized Cartan matrix of the underlying graph of the quiver `B0`. -/
def gcm (B0 : Mat n) : Mat n := fun i j => if i = j then 2 else -(ucount B0 i j : ℤ)

/-- The quiver has no loops. -/
def LoopFree (B0 : Mat n) : Prop := ∀ i, (B0 i i).toNat = 0

lemma ucount_comm (B0 : Mat n) (i j : Fin n) : ucount B0 i j = ucount B0 j i := by
  unfold ucount; omega

lemma isCartanLike_gcm (B0 : Mat n) : IsCartanLike (gcm B0) where
  symm i j := by
    unfold gcm
    by_cases h : i = j
    · subst h; rfl
    · rw [if_neg (Ne.symm h), if_neg h, ucount_comm]
  diag i := by simp [gcm]

lemma gcm_neg (B0 : Mat n) : ∀ i j, i ≠ j → gcm B0 i j ≤ 0 := by
  intro i j h; simp [gcm, h]

lemma gcm_congr {B0 B1 : Mat n} (h : ∀ i j, ucount B0 i j = ucount B1 i j) : gcm B0 = gcm B1 := by
  funext i j; simp [gcm, h]

/-- The `ℤ`-vector of an `ℕ`-vector. -/
def toZ (α : Fin n → ℕ) : Vec n := fun i => (α i : ℤ)

lemma toZ_injective : Function.Injective (toZ : (Fin n → ℕ) → Vec n) := by
  intro α β h; funext i; have := congrFun h i; simp only [toZ] at this; exact_mod_cast this

lemma dimv_eq_toZ {k : Type} [Field k] {B0 : Mat n} (V : Rep k B0) : V.dimv = toZ (dimN V) := rfl

/-- At a sink, the BGP reflection of dimension vectors is the simple reflection of `gcm`. -/
lemma reflVec_eq_r {B : Mat n} {v : Fin n} (hsink : ∀ j, (B v j).toNat = 0) (x : Vec n) :
    reflVec B v x = r (gcm B) v *ᵥ x := by
  rw [r_mulVec]
  have hu : ∀ j, (ucount B v j : ℤ) = ((B j v).toNat : ℤ) := fun j => by
    simp [ucount, hsink j]
  have hS : (gcm B *ᵥ x) v = 2 * x v - ∑ j, ((B j v).toNat : ℤ) * x j := by
    simp only [Matrix.mulVec, dotProduct, gcm]
    have : ∀ j, (if v = j then (2 : ℤ) else -(ucount B v j : ℤ)) * x j =
        (if v = j then 2 * x j else 0) - ((B j v).toNat : ℤ) * x j := by
      intro j
      by_cases h : v = j
      · subst h; simp [hsink v]
      · simp [h, hu j]
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  funext j
  by_cases hj : j = v
  · subst hj
    rw [reflVec_self, Pi.sub_apply, Pi.smul_apply, hS]
    simp [simple]; ring
  · rw [reflVec_ne B hj, Pi.sub_apply, Pi.smul_apply]
    simp [simple, Pi.single_eq_of_ne hj]

/-! ### Reorientation -/

/-- Reorient all edges at `v` towards `v`. -/
def sinkAt (B : Mat n) (v : Fin n) : Mat n := fun i j =>
  if j = v then (if i = v then 0 else (ucount B i v : ℤ)) else if i = v then 0 else B i j

/-- Reorient all edges at `v` away from `v`. -/
def srcAt (B : Mat n) (v : Fin n) : Mat n := fun i j =>
  if i = v then (if j = v then 0 else (ucount B v j : ℤ)) else if j = v then 0 else B i j

lemma ucount_sinkAt {B : Mat n} (hl : LoopFree B) (v : Fin n) :
    ∀ i j, ucount (sinkAt B v) i j = ucount B i j := by
  intro i j
  by_cases hi : i = v <;> by_cases hj : j = v
  · rw [hi, hj]
    simp only [ucount, sinkAt, if_true, Int.toNat_zero]
    have := hl v; omega
  · rw [hi]
    simp only [ucount, sinkAt, hj, if_false, if_true, Int.toNat_zero, Int.toNat_natCast]
    omega
  · rw [hj]
    simp only [ucount, sinkAt, hi, if_false, if_true, Int.toNat_zero, Int.toNat_natCast]
    omega
  · simp only [ucount, sinkAt, hi, hj, if_false]

lemma ucount_srcAt {B : Mat n} (hl : LoopFree B) (v : Fin n) :
    ∀ i j, ucount (srcAt B v) i j = ucount B i j := by
  intro i j
  by_cases hi : i = v <;> by_cases hj : j = v
  · rw [hi, hj]
    simp only [ucount, srcAt, if_true, Int.toNat_zero]
    have := hl v; omega
  · rw [hi]
    simp only [ucount, srcAt, hj, if_false, if_true, Int.toNat_zero, Int.toNat_natCast]
    omega
  · rw [hj]
    simp only [ucount, srcAt, hi, if_false, if_true, Int.toNat_zero, Int.toNat_natCast]
    omega
  · simp only [ucount, srcAt, hi, hj, if_false]

lemma isSinkRefl_sinkAt (B : Mat n) (v : Fin n) : IsSinkRefl v (sinkAt B v) (srcAt B v) where
  sinkB j := by unfold sinkAt; by_cases hj : j = v <;> simp [hj]
  srcR j := by unfold srcAt; by_cases hj : j = v <;> simp [hj]
  outR j := by
    unfold sinkAt srcAt
    by_cases hj : j = v
    · subst hj; simp
    · simp [hj, ucount_comm B v j]
  same i j hi hj := by unfold sinkAt srcAt; simp [hi, hj]

lemma loopFree_of_ucount {B B' : Mat n} (h : ∀ i j, ucount B' i j = ucount B i j) (hl : LoopFree B) :
    LoopFree B' := by
  intro i
  have := h i i
  simp only [ucount, hl i] at this
  omega

/-! ### Counting indecomposables and reflections -/

/-- There are `N` pairwise non-isomorphic indecomposable representations of dimension `α`. -/
def PhiN (k : Type) [Field k] (B0 : Mat n) (α : Fin n → ℕ) (N : ℕ) : Prop :=
  ∃ f : Fin N → RepCl k B0, Function.Injective f ∧ ∀ i, (f i).Indec ∧ (f i).dim = α

section Refl

variable {k : Type} [Field k] {B R : Mat n} {v : Fin n} (hr : IsSinkRefl v B R)

include hr in
/-- `PhiN` is invariant under admissible BGP reflections. -/
theorem phiN_reflect {α β : Fin n → ℕ} (hne : toZ α ≠ simple v) (hβ : toZ β = reflVec B v (toZ α))
    (N : ℕ) : PhiN k B α N ↔ PhiN k R β N := by
  constructor
  · rintro ⟨f, hf, hfi⟩
    have hV : ∀ i, IsIndec (Quotient.out (f i)) ∧ (Quotient.out (f i)).dimv = toZ α := by
      intro i
      have h1 := (hfi i).1
      have h2 := (hfi i).2
      rw [← RepCl.mk_out (f i)] at h1 h2
      exact ⟨h1, by rw [dimv_eq_toZ]; exact congrArg toZ h2⟩
    refine ⟨fun i => RepCl.mk (Sp hr (Quotient.out (f i))), fun i j hij => ?_, fun i => ?_⟩
    · obtain ⟨φ⟩ := RepCl.mk_eq_iff.1 hij
      apply hf
      rw [← RepCl.mk_out (f i), ← RepCl.mk_out (f j)]
      exact RepCl.mk_eq_iff.2 (iso_of_Sp_iso hr (hV i).1 (hV j).1 (by rw [(hV i).2]; exact hne)
        (by rw [(hV j).2]; exact hne) φ)
    · have := Sp_indec_dimv hr (hV i).1 (by rw [(hV i).2]; exact hne)
      refine ⟨this.1, ?_⟩
      apply toZ_injective
      rw [RepCl.dim_mk, ← dimv_eq_toZ, this.2, (hV i).2, hβ]
  · rintro ⟨f, hf, hfi⟩
    have hW : ∀ i, IsIndec (Quotient.out (f i)) ∧ (Quotient.out (f i)).dimv = reflVec B v (toZ α) := by
      intro i
      have h1 := (hfi i).1
      have h2 := (hfi i).2
      rw [← RepCl.mk_out (f i)] at h1 h2
      exact ⟨h1, by rw [dimv_eq_toZ, ← hβ]; exact congrArg toZ h2⟩
    have hα : ∀ i, 0 ≤ toZ α i := fun i => by simp [toZ]
    choose V hV hVd hVi using fun i => exists_Sp_iso hr hα (hW i).1 (hW i).2
    refine ⟨fun i => RepCl.mk (V i), fun i j hij => ?_, fun i => ⟨hV i, ?_⟩⟩
    · obtain ⟨φ⟩ := RepCl.mk_eq_iff.1 hij
      apply hf
      rw [← RepCl.mk_out (f i), ← RepCl.mk_out (f j)]
      exact RepCl.mk_eq_iff.2 ⟨((hVi i).some.trans (Sp.mapIso hr φ)).trans (hVi j).some.symm⟩
    · apply toZ_injective
      rw [RepCl.dim_mk, ← dimv_eq_toZ, hVd i]

end Refl

/-! ### Connected support -/

/-- Indecomposable representations have connected support. -/
theorem suppConn_of_indec {k : Type} [Field k] {B0 : Mat n} {V : Rep k B0}
    (hV : IsIndec V) : SuppConn (gcm B0) V.dimv := by
  classical
  intro i0 j0 hi0 hj0
  by_contra hcon
  let rel := fun a b => V.dimv a ≠ 0 ∧ V.dimv b ≠ 0 ∧ gcm B0 a b ≠ 0
  let A : Fin n → Prop := fun a => Relation.ReflTransGen rel i0 a
  have hA : ∀ a, A a → V.dimv a ≠ 0 := by
    intro a ha
    induction ha with
    | refl => exact hi0
    | tail _ hbc _ => exact hbc.2.1
  have hzero : ∀ a, V.dimv a = 0 → ∀ y : V.V a, y = 0 := by
    intro a ha y
    have : finrank k (V.V a) = 0 := by simpa [Rep.dimv] using ha
    haveI := Module.finrank_zero_iff.1 this
    exact Subsingleton.elim _ _
  have hedge : ∀ a b, (B0 a b).toNat ≠ 0 → a ≠ b → gcm B0 a b ≠ 0 ∧ gcm B0 b a ≠ 0 := by
    intro a b hab hne
    simp only [gcm, hne, Ne.symm hne, if_false, ne_eq, neg_eq_zero, Nat.cast_eq_zero]
    unfold ucount; omega
  have hpos : ∀ {a b : Fin n} (x : Fin (B0 a b).toNat), (B0 a b).toNat ≠ 0 := fun x h => by
    rw [h] at x; exact x.elim0
  let e : HomSp V V := HomSp.mk' (fun a => if A a then LinearMap.id else 0) (by
    intro a b x y
    by_cases ha : A a <;> by_cases hb : A b
    · simp [ha, hb]
    · have hab : a ≠ b := fun h => hb (h ▸ ha)
      have hBz : V.dimv b = 0 := by
        by_contra hb0
        exact hb (Relation.ReflTransGen.tail ha ⟨hA a ha, hb0, (hedge a b (hpos x) hab).1⟩)
      simp [ha, hb, hzero b hBz (V.arr a b x y)]
    · have hab : a ≠ b := fun h => ha (h ▸ hb)
      have hAz : V.dimv a = 0 := by
        by_contra ha0
        exact ha (Relation.ReflTransGen.tail hb ⟨hA b hb, ha0, (hedge a b (hpos x) hab).2⟩)
      simp [ha, hb, hzero a hAz y]
    · simp [ha, hb])
  have hee : HomSp.comp e e = e := by
    apply HomSp.ext'
    intro a y
    by_cases ha : A a <;> simp [e, ha]
  have hnz : ∀ a, V.dimv a ≠ 0 → ∃ y : V.V a, y ≠ 0 := by
    intro a ha
    have : 0 < finrank k (V.V a) := by
      rw [Nat.pos_iff_ne_zero]; intro h0; apply ha; simp [Rep.dimv, h0]
    exact Module.finrank_pos_iff_exists_ne_zero.1 this
  rcases hV.idem e hee with h0 | h1
  · obtain ⟨y, hy⟩ := hnz i0 hi0
    have := congrArg (fun f : HomSp V V => f.1 i0 y) h0
    simp [e, show A i0 from Relation.ReflTransGen.refl] at this
    exact hy this
  · obtain ⟨y, hy⟩ := hnz j0 hj0
    have := congrArg (fun f : HomSp V V => f.1 j0 y) h1
    simp [e, show ¬ A j0 from hcon] at this
    exact hy this.symm

end QuiverMutation.KacThm
