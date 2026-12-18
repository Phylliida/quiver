import QuiverMutation.Seven.Subdivision.Commute
namespace QuiverMutation.Seven
open Subdivision Patterns FiniteType
variable {n m : ℕ} {B M A : Mat n} {x y z k : Fin n}

lemma Subdivision.Split.slim (s : Split A B x y z) (pole : ∀ i, A i z = 0) (a : Slim B x) : Slim A x := by
  let p := Equiv.swap z y
  have trans (i) (h : A x i ≠ 0) : B x (p i) ≠ 0 := by
    have zi : i ≠ z := fun e => h (e.symm ▸ pole x)
    by_cases yi : i = y
    · subst i;rw [show p y = z by simp [p],s.left];exact h
    rw [show p i = i from Equiv.swap_apply_of_ne_of_ne zi yi]
    rw [s.keep _ _ s.xz zi (by unfold Pair;have := s.diff;grind)];exact h
  intro i j k d e f
  simpa only [p.injective.eq_iff] using a _ _ _ (trans i d) (trans j e) (trans k f)

lemma Through.smaller (g : Through B x z y) (pass : Pass B) (hm : 0 < m) {u : Fin m → Fin n}
    (inj : Function.Injective u) (nz : ∀ i, u i ≠ z) : Pass ((mutate z B).submatrix u u) := by
  obtain ⟨S,t⟩ := pass.thin_step g.sk z
  refine ⟨⟨_,t.submatrix inj hm⟩,fun f => pass.2 ?_⟩
  let A : Mat n := fun i j => if i = z ∨ j = z then 0 else mutate z B i j
  have eq : A.submatrix u u = (mutate z B).submatrix u u := by funext i j;simp [A,nz]
  have clear (i) : A i z = 0 := by simp [A]
  have e (i j) (a : i ≠ z) (b : j ≠ z) : A i j = mutate z B i j := if_neg (not_or_intro a b)
  have s := g.split
  have split : Split A B x y z := by
    refine ⟨?_,s.sk,s.diff,s.xz,s.yz,by rw [e _ _ s.xz s.yz,s.unit],s.clear,
      by rw [e _ _ s.xz s.yz,s.left],by rw [e _ _ s.xz s.yz,s.right],s.only,
      fun i j a b c => by rw [e _ _ a b,s.keep _ _ a b c]⟩
    intro i j;unfold A;have := s.orig i j;split_ifs <;> omega
  rw [←eq] at f
  exact split.lift_forbidden (split.slim clear g.sx) (split.symm.slim clear g.sy) inj nz f

/-- The contracted pattern and the initial source may occupy different
vertex sets. Everywhere on the smaller *source* is the contradiction. -/
lemma Through.impossible (g : Through B x z y) (pass : Pass B) (ne : z ≠ k) (miss : B k z = 0)
    (lo : ∀ m, m < n → ¬Fails m) {Q : Mat m} {H : Finset (Fin m)} {L : Layout m n}
    (fit : Fits (mutate z (mutate k B)) Q H L) (fresh : z ∉ L.used H)
    (pack : ∀ {r} {T : Mat r}, Stretch T Q H → Forbidden T) : False := by
  cases n with
  | zero => exact Fin.elim0 z
  | succ n =>
    have hn : 0 < n := by by_contra! e;exact ne (Fin.ext (by omega))
    obtain ⟨j,eq⟩ := Fin.exists_succAbove_eq (Ne.symm ne)
    have inj := Fin.succAbove_right_injective (p:=z)
    have s := isSkew_submatrix (mutate_isSkew (k:=z) g.sk) z.succAbove
    have good : Everywhere ((mutate z B).submatrix z.succAbove z.succAbove) := by
      by_contra bad
      exact lo n (Nat.lt_succ_self _) ⟨_,s,g.smaller pass hn inj z.succAbove_ne,bad⟩
    have a := pack (fit.pull (u := z.succAbove) hn (fun _ h => Fin.exists_succAbove_eq (fun e => fresh (e ▸ h))))
    rw [mut_comm g.sk ne miss,←eq,submatrix_mutate inj] at a
    exact good.avoid s (mutEquiv_mutateSeq _ [j]) a
end QuiverMutation.Seven
