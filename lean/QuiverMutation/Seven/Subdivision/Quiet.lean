import QuiverMutation.Seven.Subdivision.Smaller

/-! # Three consecutive untouched interior vertices are impossible

In the target M the labelled occurrence covers every vertex except
possibly k. `mutate k M` is the source. No smaller `Fails` is allowed.
These hypotheses alone are preserved by a turn at a quiet vertex. -/
namespace QuiverMutation.Seven.Subdivision
open Patterns
variable {n m : ℕ} {M : Mat n} {k : Fin n} {Q : Mat m} {H : Finset (Fin m)}
  {L : Layout m n} {w : Fin m} {i a : ℕ}

def Quiet (M : Mat n) (k x : Fin n) := x ≠ k ∧ M k x = 0

structure Stage (M : Mat n) (k : Fin n) (Q : Mat m) (H : Finset (Fin m)) (L : Layout m n) : Prop where
  sk : IsSkew M
  input : Pass (mutate k M)
  lo : ∀ m, m < n → ¬Fails m
  fit : Fits M Q H L
  full : ∀ i, i ≠ k → i ∈ L.used H
  pack : ∀ {r} {T : Mat r}, Stretch T Q H → Forbidden T

namespace Stage
variable (s : Stage M k Q H L) (h : w ∈ H)
include s h
lemma only (l : 0 < i) (u : i < L.len w) (q : Quiet M k (L.path w i))
    (x) (a : x ≠ L.path w (i-1)) (b : x ≠ L.path w (i+1)) : M (L.path w i) x = 0 := by
  by_cases t : x=k
  · rw [t,s.sk k,q.2,neg_zero]
  exact (s.fit.build.path w h).only _ l u _ (s.full x t) a b

lemma slim (l : 0 < i) (u : i < L.len w) (q : Quiet M k (L.path w i)) : Slim M (L.path w i) := by
  have g (x) (t : M (L.path w i) x ≠ 0) : x=L.path w (i-1) ∨ x=L.path w (i+1) := by
    by_contra! no;exact t (s.only h l u q x no.1 no.2)
  intro x y z a b c;rcases g x a with a|a <;> rcases g y b with b|b <;> rcases g z c with c|c <;> grind

lemma flip (l : 0 < i) (u : i < L.len w) (q : Quiet M k (L.path w i))
    (turn : M (L.path w (i-1)) (L.path w i) = -M (L.path w i) (L.path w (i+1))) :
    Stage (mutate (L.path w i) M) k Q H L ∧ Pole M (L.path w i) := by
  have all (j) : M (L.path w i) j = 0 ∨ M (L.path w i) j = M (L.path w i) (L.path w (i+1)) := by
    by_cases a : j = L.path w (i-1)
    · right;rw [a,s.sk,turn,neg_neg]
    by_cases b : j = L.path w (i+1)
    · right;rw [b]
    exact .inl (s.only h l u q _ a b)
  have pole : Pole M (L.path w i) := by
    rcases le_total 0 (M (L.path w i) (L.path w (i+1))) with g|g
    · left;intro j;rcases all j with t|t <;> omega
    right;intro j;rcases all j with t|t <;> omega
  have keep := mut_away_row s.sk q.1 q.2
  have b : Pole (mutate k M) (L.path w i) := by unfold Pole; simp_rw [keep];exact pole
  have d : Slim (mutate k M) (L.path w i) := by unfold Slim; simp_rw [keep];exact s.slim h l u q
  refine ⟨⟨mutate_isSkew s.sk,?_,s.lo,s.fit.flip_other s.sk pole ?_,s.full,s.pack⟩,pole⟩
  · rw [← mut_comm s.sk q.1 q.2];exact s.input.flip (mutate_isSkew s.sk) b d
  intro j hj eq;exact s.fit.build.new w h j hj ⟨_,l,u,eq.symm⟩

lemma forced (l : 0 < a) (u : a+2 < L.len w)
    (x : Quiet M k (L.path w a)) (z : Quiet M k (L.path w (a+1))) (y : Quiet M k (L.path w (a+2))) :
    M (L.path w a) (L.path w (a+1)) = -M (L.path w (a+1)) (L.path w (a+2)) := by
  let f := L.path w
  have g := s.fit.wire w h
  have p := g.unit a (by omega);have q := g.unit (a+1) (by omega)
  by_contra bad
  have dir : M (f a) (f (a+1)) = M (f (a+1)) (f (a+2)) := by
    change |M (L.path w (a+1)) (L.path w (a+2))| = 1 at q;unfold f;rcases isUnit_sign p with t|t <;> rcases isUnit_sign q with b|b <;> omega
  have t : Through M (f a) (f (a+1)) (f (a+2)) := by
    refine ⟨s.sk,g.inj _ _ (by omega) (by omega),(g.inj _ _ (by omega) u.le).symm,
      g.inj _ _ (by omega) u.le,p,dir,?_,s.only h (by omega) (by omega) z,
      s.slim h l (by omega) x,s.slim h (by omega) u y⟩
    exact s.only h l (by omega) x _ (g.apart u.le (by omega) (by omega)) (g.apart u.le (by omega) (by omega))
  have b := t.transfer x.1 z.1 y.1 x.2 z.2 y.2
  have step := s.fit.suppress h l u t.split
  apply b.impossible s.input z.1 (by rw [mutate_apply_k_left,z.2,neg_zero]) s.lo _ (s.fit.not_used h u) s.pack
  simpa using step
end Stage
end QuiverMutation.Seven.Subdivision
