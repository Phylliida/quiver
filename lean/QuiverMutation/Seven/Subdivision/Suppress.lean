import QuiverMutation.Seven.Subdivision.Drop
namespace QuiverMutation.Seven
open Subdivision
variable {n m : ℕ} {A B : Mat n} {Q : Mat m} {H : Finset (Fin m)} {L : Layout m n} {k : Fin m} {a : ℕ}

def Layout.shrink (L : Layout m n) (k : Fin m) (a : ℕ) : Layout m n :=
  ⟨L.e, fun i => if i=k then short (L.path i) a else L.path i,
    fun i => if i=k then L.len i-1 else L.len i⟩

lemma Layout.smaller (L : Layout m n) (H k a i) : (L.shrink k a).keep H i ⊆ L.keep H i := by
  rintro x (h|⟨j,u,v,t⟩)
  · exact .inl h
  right;refine ⟨j,u,v,?_⟩
  by_cases e : j=k
  · subst j;apply short_in (a:=a);simpa [shrink] using t
  simpa [shrink,e] using t

namespace Fits
variable (g : Fits B Q H L) (hk : k ∈ H) (lo : 0 < a) (hi : a+2 < L.len k)
include g hk hi
lemma not_used : L.path k (a+1) ∉ (L.shrink k a).used H := by
  have c := g.wire k hk
  rintro (⟨i,eq⟩|⟨j,h,mem⟩)
  · change L.e i = _ at eq
    by_cases b : i=k
    · subst i;rw [←g.mark k hk] at eq;exact c.apart (by omega) (by omega) (by omega) eq
    exact c.fresh (a+1) (by omega) (by omega) (.inl ⟨_,b,eq⟩)
  by_cases b : j=k
  · subst j;simp only [Layout.shrink,if_true] at mem
    obtain ⟨i,_,u,eq⟩ := mem;exact skip_ne c hi i u.le eq
  simp only [Layout.shrink,if_neg b] at mem
  exact c.fresh (a+1) (by omega) (by omega) (.inr ⟨_,h,b,mem⟩)

include lo
lemma suppress (s : Split A B (L.path k a) (L.path k (a+2)) (L.path k (a+1))) :
    Fits A Q H (L.shrink k a) := by
  have w := g.wire k hk
  have far {x} (h : x ∈ L.keep H k) (j) (l : 0 < j) (u : j < L.len k) : x ≠ L.path k j :=
    fun e => w.fresh _ l u (e ▸ h)
  have eq {x y} (h : x ∈ L.keep H k) (t : y ∈ L.used H) (u : y ≠ L.path k (a+1)) : A x y = B x y := by
    symm;apply s.keep _ _ (far h _ (by omega) (by omega)) u
    rintro (b|b)
    · exact far h _ lo (by omega) b.1
    exact far h _ (by omega) hi b.1
  have other {i} (h : i ∈ H) (ne : i ≠ k) (j) (l : j ≤ L.len i) := g.pending hk h ne j l
  have edge {i} (h : i ∈ H) (ne : i ≠ k) (j) (l : j < L.len i) :=
    eq (other h ne j l.le) (g.used_path h _ l) (far (other h ne _ l) _ (by omega) (by omega))
  refine ⟨?_,?_,?_,?_⟩
  · intro i j u v
    have ki : i ≠ k := fun e => u (e.symm ▸ hk)
    have kj : j ≠ k := fun e => v (e.symm ▸ hk)
    exact (eq (L.member H ki) (L.base H j) (far (L.member H kj) _ (by omega) (by omega))).trans (g.core i j u v)
  · intro i h
    have sub := L.smaller H k a i
    by_cases b : i=k
    · subst i
      rw [show (L.shrink k a).path k = short (L.path k) a by simp [Layout.shrink],
        show (L.shrink k a).len k = L.len k-1 by simp [Layout.shrink]]
      have c := short_cord w hi s
      obtain ⟨x,y,u,v,l,r,_⟩ := g.ends k hk
      refine ⟨c.len,?_,?_,c.inj,fun j p q e => c.fresh _ p q (sub e),c.unit,?_⟩
      · rw [short_left,l];exact (L.shrink k a).member _ (fun e => u (e.symm ▸ hk))
      · rw [short_last hi,r];exact (L.shrink k a).member _ (fun e => v (e.symm ▸ hk))
      intro j p q z m;exact c.only _ p q _ (m.imp (fun h => sub h) id)
    rw [show (L.shrink k a).path i = L.path i by simp [Layout.shrink,b],
      show (L.shrink k a).len i = L.len i by simp [Layout.shrink,b]]
    have c := g.wire i h
    obtain ⟨x,y,u,v,l,r,_⟩ := g.ends i h
    refine ⟨c.len,?_,?_,c.inj,fun j p q e => c.fresh _ p q (sub e),?_,?_⟩
    · rw [l];exact (L.shrink k a).member _ (fun e => u (e.symm ▸ h))
    · rw [r];exact (L.shrink k a).member _ (fun e => v (e.symm ▸ h))
    · intro j t;rw [edge h b j t];exact c.unit _ t
    intro j p q z m u v
    have fresh : z ≠ L.path k (a+1) := by
      intro t;apply g.not_used hk hi;rw [←t]
      rcases m with f|f
      · exact Layout.used_of_keep f
      exact .inr ⟨i,h,by simpa [Layout.shrink,b] using f⟩
    have old : Active (L.keep H i) (L.path i) (L.len i) z := m.imp (fun h => sub h) id
    have use : z ∈ L.used H := old.elim Layout.used_of_keep (fun y => .inr ⟨_,h,y⟩)
    rw [eq (other h b j q.le) use fresh];exact c.only _ p q z old u v
  · intro i t
    by_cases b : i=k
    · subst i;simp only [Layout.shrink,if_true,short_mark hi,g.mark k hk]
    simpa [Layout.shrink,b] using g.mark _ t
  intro i t
  obtain ⟨x,y,u,v,l,r,ab,z⟩ := g.ends i t
  refine ⟨x,y,u,v,?_,?_,?_,z⟩
  · by_cases b : i=k <;> simp [Layout.shrink,b,short_left] <;> first | exact l | rwa [←b]
  · by_cases b : i=k
    · subst i;simpa [Layout.shrink,short_last hi] using r
    simpa [Layout.shrink,b] using r
  intro q;refine Iff.trans ?_ (ab q)
  by_cases b : i=k
  · subst i;simp only [Layout.shrink,if_true];exact short_seen w hi s q
  simp only [Layout.shrink,if_neg b];unfold Seen;exact exists_congr fun j => and_congr_right fun u => by rw [edge t b j u]
end Fits
end QuiverMutation.Seven
