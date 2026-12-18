import QuiverMutation.Seven.Subdivision.Suppress

namespace QuiverMutation.Seven
open Subdivision
variable {n m : ℕ} {B M S : Mat n} {x y z k : Fin n}

lemma mut_away_row (sk : IsSkew B) (h : z ≠ k) (e : B k z = 0) (i) : mutate k B z i = B z i := by
  have g := sk k z
  by_cases t : i=k
  · subst i;rw [mutate_apply_k_right,g,e,neg_zero,neg_zero]
  exact unchanged h t (.inl (by omega))

lemma mut_comm (sk : IsSkew B) (ne : z ≠ k) (e : B k z = 0) :
    mutate z (mutate k B) = mutate k (mutate z B) := by
  have e' : B z k = 0 := by rw [sk k z,e,neg_zero]
  funext i j
  have a (i) : mutate k B i z = B i z := by rw [mutate_isSkew sk z,mut_away_row sk ne e,sk z i]
  have b (i) : mutate z B i k = B i k := by rw [mutate_isSkew sk k,mut_away_row sk ne.symm e',sk k i]
  by_cases u : i=z
  · subst i;rw [mutate_apply_k_left,mut_away_row sk ne e,mut_away_row (mutate_isSkew sk) ne (by rw [mutate_apply_k_right,e,neg_zero]),mutate_apply_k_left]
  by_cases v : i=k
  · subst i;rw [mutate_apply_k_left,mut_away_row (mutate_isSkew sk) ne.symm (by rw [mutate_apply_k_right,e',neg_zero]),mutate_apply_k_left,mut_away_row sk ne.symm e']
  by_cases r : j=z
  · subst j;rw [mutate_apply_k_right,a,mutate_isSkew (mutate_isSkew sk) z,
      mut_away_row (mutate_isSkew sk) ne (by rw [mutate_apply_k_right,e,neg_zero]),mutate_apply_k_left,sk z i]
  by_cases t : j=k
  · subst j;rw [mutate_apply_k_right,b,mutate_isSkew (mutate_isSkew sk) k,
      mut_away_row (mutate_isSkew sk) ne.symm (by rw [mutate_apply_k_right,e',neg_zero]),mutate_apply_k_left,sk k i]
  conv_lhs => rw [mutate,if_neg (not_or_intro u r),a,mut_away_row sk ne e,mutate,if_neg (not_or_intro v t)]
  conv_rhs => rw [mutate,if_neg (not_or_intro v t),b,mut_away_row sk ne.symm e',mutate,if_neg (not_or_intro u r)]
  ring

structure Through (B : Mat n) (x z y : Fin n) : Prop where
  sk : IsSkew B
  xz : x ≠ z
  yz : y ≠ z
  xy : x ≠ y
  unit : |B x z| = 1
  way : B x z = B z y
  far : B x y = 0
  only : ∀ i, i ≠ x → i ≠ y → B z i = 0
  sx : Slim B x
  sy : Slim B y

namespace Through
variable (g : Through B x z y)
include g
lemma split : Split (mutate z B) B x y z :=
  of_through g.sk g.xz g.yz g.xy g.unit g.way g.far g.only

lemma transfer (hx : x ≠ k) (hz : z ≠ k) (hy : y ≠ k) (a : B k x = 0) (b : B k z = 0) (c : B k y = 0) :
    Through (mutate k B) x z y := by
  have e := mut_away_row g.sk hx a
  have f := mut_away_row g.sk hz b
  have u := mut_away_row g.sk hy c
  refine ⟨mutate_isSkew g.sk,g.xz,g.yz,g.xy,by rw [e,g.unit],by rw [e,f,g.way],by rw [e,g.far],
    fun i l r => (f i).trans (g.only _ l r),?_,?_⟩
  · intro i j k;simpa only [e] using g.sx i j k
  intro i j k;simpa only [u] using g.sy i j k

end Through
end QuiverMutation.Seven
