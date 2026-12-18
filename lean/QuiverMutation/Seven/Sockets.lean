import QuiverMutation.Seven.Necessity

/-! # Validating the pattern indices

Every slot has two unit neighbors off the slot set and no other
neighbors. In particular each compressed diagram is an instance of
the family in which every substituted path has length two. -/
namespace QuiverMutation.Seven
variable {n m : ℕ} {B : Mat n} {Q : Mat m} {H : Finset (Fin m)}

def Sockets (Q : Mat m) (H : Finset (Fin m)) := ∀ k ∈ H,
    ∃ x y : Fin m, x ∉ H ∧ y ∉ H ∧ x ≠ y ∧ |Q x k| = 1 ∧ |Q k y| = 1 ∧
      ∀ j, j ≠ x → j ≠ y → Q k j = 0

instance (Q : Mat m) (H : Finset (Fin m)) : Decidable (Sockets Q H) := by
  unfold Sockets;infer_instance

lemma Sockets.realize (h : Sockets Q H) (e : Fin m ↪ Fin n)
    (eq : B.submatrix e e = Q) : Stretch B Q H := by
  classical
  choose x y A using (show ∀ k : Fin m, ∃ x y, k ∈ H → x ∉ H ∧ y ∉ H ∧ x ≠ y ∧
      |Q x k| = 1 ∧ |Q k y| = 1 ∧ ∀ j, j ≠ x → j ≠ y → Q k j = 0 from by
    intro k;by_cases hk : k ∈ H
    · obtain ⟨a,b,t⟩ := h _ hk;exact ⟨a,b,fun _ => t⟩
    exact ⟨k,k,fun t => (hk t).elim⟩)
  let f (k : Fin m) (i : ℕ) := if i = 0 then e (x k) else if i = 1 then e k else e (y k)
  let L : Layout m n := ⟨e,f,fun _ => 2⟩
  have b (i j) : B (e i) (e j) = Q i j := congrFun (congrFun eq i) j
  have active (k : Fin m) {v} (hv : Active (L.keep H k) (f k) 2 v) : ∃ i, e i = v := by
    rcases hv with (⟨j,_,rfl⟩|⟨j,_,_,i,lo,hi,rfl⟩)|⟨i,lo,hi,rfl⟩
    · exact ⟨j,rfl⟩
    · change i < 2 at hi;obtain rfl : i = 1 := (by omega);exact ⟨j,rfl⟩
    · obtain rfl : i = 1 := (by omega);exact ⟨k,rfl⟩
  refine ⟨L,fun i j _ _ => b i j,?_,fun k _ => rfl,?_⟩
  · intro k hk
    obtain ⟨u,v,w,r,t,z⟩ := A k hk
    have l : x k ≠ k := fun p => u (p.symm ▸ hk)
    have g : y k ≠ k := fun p => v (p.symm ▸ hk)
    change Cord B (L.keep H k) (f k) 2
    refine ⟨by decide,L.member H l,L.member H g,?_,?_,?_,?_⟩
    · intro i j ij le
      interval_cases j <;> try omega
      all_goals have hh : i ≤ 1 := by omega
      all_goals interval_cases i <;> first | omega | exact e.injective.ne l | exact e.injective.ne w | exact e.injective.ne g.symm
    · intro i lo hi;obtain rfl : i = 1 := by omega
      rintro (⟨j,ne,a⟩|⟨j,_,ne,i,lo,hi,a⟩)
      · exact ne (e.injective a)
      change i < 2 at hi;obtain rfl : i = 1 := (by omega);exact ne (e.injective a)
    · intro i hi;interval_cases i
      · exact (congrArg abs (b (x k) k)).trans r
      · exact (congrArg abs (b k (y k))).trans t
    · intro i lo hi a act p q;obtain rfl : i = 1 := by omega
      obtain ⟨j,rfl⟩ := active _ act
      exact (b k j).trans (z _ (fun r => p (congrArg e r)) (fun r => q (congrArg e r)))
  · intro k hk;obtain ⟨u,v,_,_,_,z⟩ := A k hk
    refine ⟨x k,y k,u,v,rfl,rfl,?_,z⟩
    rw [← b,← b];exact pair_alphabet B (f k)

namespace Patterns
set_option maxHeartbeats 12000000 in
theorem socket_check (h : Head) (s : Stem) (t : Tip) : Sockets (matrix h s t) (slots h s t) := by
  cases h <;> cases s <;> cases t <;> decide +kernel

theorem self_occurrence (h : Head) (s : Stem) (t : Tip) : Forbidden (matrix h s t) :=
  .inl ⟨h,s,t,(socket_check h s t).realize (Function.Embedding.refl _) rfl⟩

theorem twin_occurrence : Forbidden twin := .inr
  (Sockets.realize (Q := twin) (H := {3}) (by decide +kernel) (Function.Embedding.refl _) rfl)
end Patterns
end QuiverMutation.Seven
