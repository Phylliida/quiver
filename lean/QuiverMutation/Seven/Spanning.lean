import QuiverMutation.Seven.Exit

/-! # The two spanning cases

In a rank-minimal failure, a bad wheel must use the *entire* quiver,
and a forbidden pattern can omit at most the pivot. In particular this
reduces the reverse direction to families without any other vertices. -/
namespace QuiverMutation.Seven
open Patterns FiniteType
variable {n m : ℕ} {B S : Mat n} {k : Fin n} {Q : Mat m} {H : Finset (Fin m)}

lemma Exit.no_sub (e : Exit B k) (hm : 0 < m) (lt : m < n) {u : Fin m → Fin n}
    (hu : Function.Injective u) (atK : k ∈ Set.range u) : ¬Forbidden ((mutate k B).submatrix u u) := by
  obtain ⟨j,rfl⟩ := atK
  rw [submatrix_mutate hu]
  exact (e.proper hm lt u hu).avoid (isSkew_submatrix e.skew u) (mutEquiv_mutateSeq _ [j])

lemma Exit.covers (e : Exit B k) {L : Layout m n} (valid : Fits (mutate k B) Q H L)
    (pack : ∀ {r} {T : Mat r}, Stretch T Q H → Forbidden T) :
    ∀ v, v ≠ k → v ∈ L.used H := by
  intro v ne
  by_contra absent
  cases n with
  | zero => exact Fin.elim0 k
  | succ n =>
    have small : 0 < n := by
      by_contra! le;obtain rfl : n = 0 := (by omega);exact ne (Fin.ext (by omega))
    have keep : L.used H ⊆ Set.range v.succAbove := fun _ h =>
      Fin.exists_succAbove_eq (fun eq => absent (eq ▸ h))
    exact e.no_sub small (Nat.lt_succ_self n) (u := v.succAbove) Fin.succAbove_right_injective
      (Fin.exists_succAbove_eq ne.symm) (pack (valid.pull small keep))

/-- A template occupying every non-pivot position. -/
def FullPattern (B : Mat n) (k : Fin n) :=
  (∃ h s t, ∃ L : Layout (size h s t) n, Fits B (matrix h s t) (slots h s t) L ∧
    ∀ v, v ≠ k → v ∈ L.used (slots h s t)) ∨
  (∃ L : Layout 5 n, Fits B twin {3} L ∧ ∀ v, v ≠ k → v ∈ L.used {3})

lemma Exit.covers_pattern (e : Exit B k) (f : Forbidden (mutate k B)) : FullPattern (mutate k B) k := by
  rcases f with ⟨h,s,t,L,a⟩|⟨L,a⟩
  · exact .inl ⟨h,s,t,L,a,e.covers a (fun sub => .inl ⟨h,s,t,sub⟩)⟩
  exact .inr ⟨L,a,e.covers a (fun sub => .inr sub)⟩

/-- A failed sign rule on a proper rim plus pivot would contradict
realizability of that induced subquiver. -/
lemma Exit.covers_wheel (e : Exit B k) (a : Thin B S) {d} {w : Fin d → Fin n}
    (cy : IsChordlessCycle (mutate k B) w) (str : Straddles B k w)
    (bad : ¬Rule (compMut S B k) (mutate k B) w) : d+1 = n := by
  have lt := str.lt cy
  by_contra wrong
  let u : Fin (d+1) → Fin n := Fin.cons k w
  have us (i : Fin d) : u i.succ = w i := Fin.cons_succ _ _ _
  have hu : Function.Injective u := by
    intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exact (str.1 _ (by rw [←us];exact h.symm)).elim
    · exact (str.1 _ (by rw [←us];exact h)).elim
    · rw [us,us] at h; exact congrArg Fin.succ (cy.inj h)
  have sm := isSkew_submatrix e.skew u
  have ma := acyclic_of_orbit sm (e.proper (Nat.succ_pos d) (by omega) u hu)
  have g := ma_transport sm ma (adm_submatrix a.adm hu) (fun i j => a.sym _ _) 0
  rw [←compMut_sub _ _ hu,←submatrix_mutate hu,show u 0 = k from rfl] at g
  have t := adm_submatrix g (Fin.succ_injective d)
  have cs : ((compMut S B k).submatrix u u).submatrix Fin.succ Fin.succ =
      (compMut S B k).submatrix w w := by funext i j;simp only [Matrix.submatrix_apply,us]
  have cb : ((mutate k B).submatrix u u).submatrix Fin.succ Fin.succ =
      (mutate k B).submatrix w w := by funext i j;simp only [Matrix.submatrix_apply,us]
  rw [cs,cb] at t
  have cc : IsChordlessCycle ((mutate k B).submatrix w w) id :=
    ⟨cy.three,Function.injective_id,cy.adj,cy.chordless⟩
  exact bad (t.2.2 _ _ cc)

/-- `d+1 = n` means there is no vertex outside the rim and hub. -/
def FullWheel (B S : Mat n) (k : Fin n) : Prop := ∃ d, ∃ w : Fin d → Fin n,
  4 ≤ d ∧ d+1 = n ∧ IsChordlessCycle (mutate k B) w ∧ Straddles B k w ∧ Critical S k w ∧
    ¬Rule (compMut S B k) (mutate k B) w

lemma Exit.alternatives (e : Exit B k) (t : Thin B S) :
    FullWheel B S k ∨ (Admissible (compMut S B k) (mutate k B) ∧ FullPattern (mutate k B) k) := by
  by_cases good : Admissible (compMut S B k) (mutate k B)
  · refine .inr ⟨good,e.covers_pattern ?_⟩
    by_contra h;exact e.out ⟨⟨_,t.move e.skew good⟩,h⟩
  left;rw [t.long_iff e.skew] at good;unfold LongWheels at good;push Not at good
  obtain ⟨d,w,l,_,cy,s,c,bad⟩ := good
  exact ⟨d,w,l,e.covers_wheel t cy s bad,cy,s,c,bad⟩
end QuiverMutation.Seven
