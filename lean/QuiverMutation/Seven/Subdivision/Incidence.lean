import QuiverMutation.Seven.Wheel.Final

/-! # Interior and core incidence in arbitrary stretched diagrams -/
namespace QuiverMutation.Seven
variable {m n : ℕ} {B : Mat n} {Q : Mat m} {H : Finset (Fin m)} {L : Layout m n}

namespace Fits
variable (g : Fits B Q H L)
include g
lemma active_used {k} (h : k ∈ H) {x} (u : x ∈ L.used H) :
    Active (L.keep H k) (L.path k) (L.len k) x := by
  rcases u with ⟨i,rfl⟩|⟨i,t,inside⟩
  · by_cases eq : i = k
    · subst i; rw [← g.mark _ h];exact (g.wire k h).atPath _ (by omega)
    exact .inl (L.member H eq)
  by_cases eq : i = k
  · subst i;exact .inr inside
  exact .inl (.inr ⟨_,t,eq,inside⟩)

lemma build : Build B Q H (L.used H) L.e L.path L.len := by
  refine ⟨fun i _ => L.base H i,fun _ _ _ _ h => L.e.injective h,g.core,?_,?_,?_,g.ends⟩
  · intro k hk;have w := g.wire k hk
    exact ⟨w.len,g.used_path hk,w.inj,w.unit,fun i l t _ u => w.only i l t _ (g.active_used hk u)⟩
  · rintro k hk j hj ⟨i,lo,hi,u⟩
    exact (g.wire k hk).fresh i lo hi (u.symm ▸ L.member H (show j ≠ k from fun eq => hj (eq.symm ▸ hk)))
  · rintro k hk j hj ne x ⟨i,lo,hi,rfl⟩ t
    exact (g.wire k hk).fresh i lo hi (.inr ⟨_,hj,ne,t⟩)

lemma roles {x} (a : x ∈ L.used H) : (∃ i, i ∉ H ∧ L.e i = x) ∨
    ∃ i ∈ H, Inside (L.path i) (L.len i) x := by
  rcases a with ⟨i,rfl⟩|z
  · by_cases h : i ∈ H
    · have := (g.wire i h).len
      exact .inr ⟨i,h,_,by omega,by omega,g.mark i h⟩
    exact .inl ⟨i,h,rfl⟩
  exact .inr z

/-- Associate to a neighbor in the compressed matrix a neighbor of the
actual vertex on the expanded path. The immediate neighbor need not be
the marked vertex. -/
def Role (L : Layout m n) (H : Finset (Fin m)) (i : Fin m) (x : Fin n) :=
  (i ∉ H ∧ L.e i = x) ∨ (i ∈ H ∧ Inside (L.path i) (L.len i) x)

lemma unique {i j x} (a : Role L H i x) (b : Role L H j x) : i = j := by
  by_contra h
  rcases a with ⟨u,rfl⟩|⟨u,a⟩ <;> rcases b with ⟨v,q⟩|⟨v,q⟩
  · exact h (L.e.injective q.symm)
  · exact g.build.new _ v _ u q
  · subst x;exact g.build.new _ u _ v a
  exact g.build.disj _ u _ v (Ne.symm h) _ a q

lemma next_to (sk : IsSkew B) (sq : IsSkew Q) {i j} (u : i ∉ H) (h : Q i j ≠ 0) :
    ∃ x, Role L H j x ∧ B (L.e i) x ≠ 0 := by
  by_cases v : j ∈ H
  · have w := g.wire j v
    have t := w.len
    obtain ⟨a,b,_,_,l,r,_,o⟩ := g.ends j v
    by_cases ia : i = a
    · subst i;refine ⟨_,.inr ⟨v,1,by omega,by omega,rfl⟩,?_⟩
      rw [←l,←abs_ne_zero,w.unit 0 (by omega)];decide
    have ib : i = b := by by_contra z;exact h (by rw [sq,o _ ia z,neg_zero])
    subst i;refine ⟨_,.inr ⟨v,L.len j-1,by omega,by omega,rfl⟩,?_⟩
    have p := w.unit (L.len j-1) (by omega)
    rw [Nat.sub_add_cancel (by omega),r] at p
    rw [←abs_ne_zero,sk,abs_neg,p];decide
  exact ⟨_,.inl ⟨v,rfl⟩,by rw [g.core i j u v];exact h⟩
end Fits

/-- A degree test expressed without finset enumeration of ambient vertices. -/
def Slim (B : Mat n) (x : Fin n) := ∀ a b c, B x a ≠ 0 → B x b ≠ 0 → B x c ≠ 0 → a=b ∨ b=c ∨ a=c

lemma Fits.slim (g : Fits B Q H L) (sk : IsSkew B) (sq : IsSkew Q) {i} (h : i ∉ H)
    (sl : Slim B (L.e i)) : Slim Q i := by
  intro a b c u v w
  obtain ⟨x,r,d⟩ := g.next_to sk sq h u
  obtain ⟨y,s,e⟩ := g.next_to sk sq h v
  obtain ⟨z,t,f⟩ := g.next_to sk sq h w
  rcases sl x y z d e f with l|l|l
  · subst y;exact .inl (g.unique r s)
  · subst z;exact .inr (.inl (g.unique s t))
  subst z;exact .inr (.inr (g.unique r t))

end QuiverMutation.Seven
