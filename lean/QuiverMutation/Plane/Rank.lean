import QuiverMutation.Plane.Driver
import QuiverMutation.DyadicDescent.Complete

/-! Reference priorities are fixed even though heights change during an epoch. -/
namespace QuiverMutation.Plane
open Matrix ST DyadicDescent
variable {n : ℕ} {U : Mat n} {b ref : Basis n} {sg : Query n} {φ : Fin n → ℝ}

noncomputable def key (φ : Fin n → ℝ) (ref : Basis n) (i : Fin n) :=
  toLex (heights φ ref i,i)
noncomputable def rank (φ : Fin n → ℝ) (ref : Basis n) (i : Fin n) :=
  (Finset.univ.filter fun j => key φ ref j < key φ ref i).card

lemma key_inj : Function.Injective (key φ ref) := by
  intro i j e; exact congrArg (fun z => (ofLex z).2) e

lemma rank_lt {i j : Fin n} : rank φ ref i < rank φ ref j ↔ key φ ref i < key φ ref j := by
  have sub {i j} (h : key φ ref i ≤ key φ ref j) :
      (Finset.univ.filter fun k => key φ ref k < key φ ref i) ⊆
      (Finset.univ.filter fun k => key φ ref k < key φ ref j) := by
    intro k hk; simp only [Finset.mem_filter,Finset.mem_univ,true_and] at *; exact hk.trans_le h
  constructor
  · exact fun h => lt_of_not_ge fun e => (not_le.mpr h) (Finset.card_le_card (sub e))
  · intro e; apply Finset.card_lt_card; refine ⟨sub e.le, fun le => ?_⟩
    have := le (Finset.mem_filter.mpr ⟨Finset.mem_univ i,e⟩); simp at this

lemma rank_inj : Function.Injective (rank φ ref) := by
  intro i j e; apply key_inj (φ := φ) (ref := ref); apply le_antisymm <;>
    apply le_of_not_gt <;> rw [←rank_lt,e] <;> exact lt_irrefl _

lemma rank_iff {i j : Fin n} : rank φ ref i < rank φ ref j ↔
    heights φ ref i < heights φ ref j ∨ heights φ ref i = heights φ ref j ∧ i < j := by
  rw [rank_lt]; exact Prod.Lex.toLex_lt_toLex

lemma prior_spec (ex : ExactHeight sg φ) (i j : Fin n) :
    prior sg ref i j = true ↔ rank φ ref i < rank φ ref j := by
  have ze (a : ℝ) : SignType.sign a = 0 ↔ a = 0 := not_iff_not.mp sign_ne_zero
  simp only [prior,decide_eq_true_eq,ex _,sign_eq_neg_one_iff,ze,sub_eq_add_neg,ev_add,ev_neg,
    rank_iff,heights]
  rw [←sub_eq_add_neg,sub_neg,sub_eq_zero]

def pos (b : Basis n) (i : Fin n) : ℤ := (b.order.symm i).val
lemma pos_inj : Function.Injective (pos b) := by
  intro i j h; unfold pos at h; exact b.order.symm.injective (Fin.ext (by omega))

def Between (b : Basis n) (i k j : Fin n) : Prop :=
  (pos b i < pos b k ∧ pos b k < pos b j) ∨ (pos b j < pos b k ∧ pos b k < pos b i)

structure Pick (U : Mat n) (f : Fin n → ℕ) (b : Basis n) (x y : Fin n) : Prop where
  earlier : f x < f y
  positive : 0 < b.contact U x y
  low : ∀ i j, i ≠ j → f i < f y → f j < f y → b.contact U i j ≤ 0
  nearest : ∀ z, f z < f y → Between b x z y → b.contact U z y ≤ 0

def Obtuse (U : Mat n) (b : Basis n) := ∀ i j, i ≠ j → b.contact U i j ≤ 0

lemma select_spec (ex : ExactHeight sg φ) (ref b : Basis n) (U : Mat n) :
    (select U sg ref b = none ∧ Obtuse U b) ∨
    ∃ x y, select U sg ref b = some (x,y) ∧ Pick U (rank φ ref) b x y := by
  let f := rank φ ref
  let E := eligible U sg ref b
  let C := (List.finRange n).filter fun j => !(E j).isEmpty
  let P := fun j => C.all fun k => !(prior sg ref k j)
  let dist := fun i j => Nat.dist (b.order.symm i).val (b.order.symm j).val
  have he (x y) : x ∈ E y ↔ f x < f y ∧ 0 < b.contact U x y := by
    simp [E,eligible,prior_spec ex,f]
  have hc (j) : j ∈ C ↔ E j ≠ [] := by simp [C,List.isEmpty_eq_false_iff]
  have mem {x y} (h : f x < f y) (p : 0 < b.contact U x y) : y ∈ C := by
    apply (hc y).mpr; have t := (he x y).mpr ⟨h,p⟩; intro e; rw [e] at t; contradiction
  have sel : select U sg ref b = (C.find? P).bind (fun y => ((E y).argmin (fun i => toLex (dist i y,i))).bind fun x => some (x,y)) := rfl
  rw [sel]
  cases hj : C.find? P with
  | none =>
    have empty (j) (hj' : j ∈ C) : False := by
      obtain ⟨m,hm,hmin⟩ := Finset.exists_min_image C.toFinset f ⟨j,List.mem_toFinset.mpr hj'⟩
      apply List.find?_eq_none.mp hj m (List.mem_toFinset.mp hm)
      apply List.all_eq_true.mpr; intro i hi
      simp only [Bool.not_eq_true',←Bool.not_eq_true, prior_spec ex]
      exact not_lt.mpr (hmin i (List.mem_toFinset.mpr hi))
    left; constructor
    · rfl
    · intro i j ij; by_contra! p
      rcases lt_or_gt_of_ne (show f i ≠ f j from fun e => ij (rank_inj e)) with h|h
      · exact empty _ (mem h p)
      · exact empty _ (mem h (by rw [Basis.symm];exact p))
  | some y =>
    have miny := List.all_eq_true.mp (show (C.all fun k => !(prior sg ref k y)) = true from List.find?_some (p := P) (a := y) hj)
    cases hx : (E y).argmin (fun i => toLex (dist i y,i)) with
    | none => exact absurd (List.argmin_eq_none.mp hx) ((hc _).mp (List.mem_of_find?_eq_some hj))
    | some x =>
      have hm : x ∈ (E y).argmin (fun i => toLex (dist i y,i)) := hx
      obtain ⟨hxy,hp⟩ := (he x y).mp (List.argmin_mem hm)
      right; refine ⟨x,y,?_,hxy,hp,?_,?_⟩
      · simp [hx]
      · intro i j ij hi hj'; by_contra! p
        have small {u} (hu : f u < f y) (m : u ∈ C) : False := by
          have t := miny u m
          simp [show prior sg ref u y = true from (prior_spec ex _ _).mpr hu] at t
        rcases lt_or_gt_of_ne (show f i ≠ f j from fun e => ij (rank_inj e)) with h|h
        · exact small hj' (mem h p)
        · exact small hi (mem h (by rw [Basis.symm];exact p))
      · intro z hz btw; by_contra! p
        apply List.not_lt_of_mem_argmin ((he z y).mpr ⟨hz,p⟩) hm
        apply Prod.Lex.left
        unfold Between pos at btw; unfold dist Nat.dist; omega
end QuiverMutation.Plane
