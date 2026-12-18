import QuiverMutation.Seven.Shorten

/-! # The two-edge normal form -/
namespace QuiverMutation.Seven
variable {n : ℕ} {B : Mat n} {V : Set (Fin n)} {f : ℕ → Fin n} {d : ℕ}

namespace Cord
variable (a : Cord B V f d)
include a
lemma left_out {x} (h : Active V (drop f) (d-1) x) (l : 3 ≤ d) :
    Active V f d x ∧ x ≠ f 1 := by
  rcases h with inV|⟨i,h,k,rfl⟩
  · exact ⟨.inl inV,fun e => a.fresh 1 (by omega) (by omega) (e ▸ inV)⟩
  rw [drop,if_neg (by omega)]
  exact ⟨a.atPath _ (by omega),a.apart (by omega) (by omega) (by omega)⟩

lemma contract (sk : IsSkew B) (len : 3 ≤ d) (same : B (f 0) (f 1) = B (f 1) (f 2)) :
    Cord (mutate (f 1) B) V (drop f) (d-1) := by
  refine ⟨by omega,a.left,?_,?_,?_,?_,?_⟩
  · rw [drop,if_neg (by omega),Nat.sub_add_cancel (by omega)];exact a.right
  · intro i j lt le;unfold drop; split_ifs <;> exact a.inj _ _ (by omega) (by omega)
  · intro i lo hi; rw [drop,if_neg (by omega)];exact a.fresh _ (by omega) (by omega)
  · intro i h;rw [a.drop_edge sk len same i h];exact a.unit _ (by omega)
  · intro i lo hi x active prev next
    obtain ⟨act,ne⟩ := a.left_out active len
    rw [drop,if_neg (by omega)]
    rw [drop,if_neg (by omega)] at next
    by_cases e : i = 1
    · subst i
      by_cases self : x = f 2
      · rw [self]; have hs : IsSkew (mutate (f 1) B) := mutate_isSkew sk
        change mutate (f 1) B (f 2) (f 2) = 0;have := hs (f 2) (f 2);omega
      have z := a.only 1 (by omega) (by omega) x act prev self
      rw [unchanged (a.apart (by omega) (by omega) (by omega)) ne (.inr z)]
      exact a.only 2 (by omega) len x act ne next
    · rw [a.after sk len (i+1) (by omega) (by omega) ne]
      rw [drop,if_neg (by omega),Nat.sub_add_cancel lo] at prev
      exact a.only (i+1) (by omega) (by omega) x act prev next

/-- Reduce without moving either endpoint or the penultimate label. In
particular simultaneous paths can subsequently be reduced independently. -/
theorem collapse (sk : IsSkew B) :
    ∃ ks : List (Fin n), ks.length ≤ 3*(d-2) ∧ Agree V B (mutateSeq ks B) ∧
    ∃ g, Cord (mutateSeq ks B) V g 2 ∧ g 0 = f 0 ∧ g 1 = f (d-1) ∧ g 2 = f d ∧
      ∀ s, Seen (mutateSeq ks B) g 2 s ↔ Seen B f d s := by
  induction d using Nat.strong_induction_on generalizing B f with
  | _ d ih =>
    have le := a.len
    by_cases h : d = 2
    · subst d; exact ⟨[],by simp,Agree.self _ _,f,a,rfl,rfl,rfl,fun _ => Iff.rfl⟩
    have len : 3 ≤ d := by omega
    obtain ⟨q,hq,b,s,e,t⟩ := a.prepare sk len
    have sq := mutateSeq_isSkew q sk
    obtain ⟨r,hr,c,g,z,u,v,w,m⟩ := ih (d-1) (by omega) (b.contract sq len t) (mutate_isSkew sq)
    refine ⟨q ++ f 1 :: r,by simp only [List.length_append,List.length_cons]; omega,?_⟩
    rw [mutateSeq_append,mutateSeq_cons]
    refine ⟨Agree.trans (C := mutateSeq r (mutate (f 1) (mutateSeq q B))) (s.trans (b.drop_base sq len)) c,g,z,u,?_,?_,fun a =>
      (m a).trans ((b.drop_seen sq len t a).trans (e a))⟩
    · rw [v,drop,if_neg (by omega),Nat.sub_add_cancel (by omega)]
    · rw [w,drop,if_neg (by omega),Nat.sub_add_cancel (by omega)]
end Cord
end QuiverMutation.Seven
