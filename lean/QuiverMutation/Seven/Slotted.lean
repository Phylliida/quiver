import QuiverMutation.Seven.NormalCord

/-! # Simultaneous path substitutions

`Stretch B Q H` is an *induced* occurrence in `B` of a pattern specified
by a small matrix `Q`. Each slot `k ∈ H` represents two unit edges with a
common middle vertex. Replace those two edges by any simple path of length
at least two between their endpoints, using the same **set** of traversal
signs. Interiors of different paths are disjoint and nonadjacent; endpoints
may be shared. The definition does not quantify over mutations. -/
namespace QuiverMutation.Seven
open Matrix
variable {m n : ℕ}

structure Layout (m n : ℕ) where
  e : Fin m ↪ Fin n
  path : Fin m → ℕ → Fin n
  len : Fin m → ℕ

namespace Layout
variable (L : Layout m n)
/-- Everything except the inside of slot `k`. -/
def keep (H : Finset (Fin m)) (k : Fin m) : Set (Fin n) :=
  {x | (∃ j, j ≠ k ∧ L.e j = x) ∨
       ∃ j ∈ H, j ≠ k ∧ Inside (L.path j) (L.len j) x}

lemma member (H : Finset (Fin m)) {k j : Fin m} (ne : j ≠ k) : L.e j ∈ L.keep H k :=
  .inl ⟨j,ne,rfl⟩

lemma mono {G H : Finset (Fin m)} (sub : G ⊆ H) (k : Fin m) : L.keep G k ⊆ L.keep H k := by
  rintro x (h|⟨j,hj,e,v⟩)
  · exact .inl h
  · exact .inr ⟨j,sub hj,e,v⟩


end Layout

structure Fits (B : Mat n) (Q : Mat m) (H : Finset (Fin m)) (L : Layout m n) : Prop where
  core : ∀ i j, i ∉ H → j ∉ H → B (L.e i) (L.e j) = Q i j
  wire : ∀ k ∈ H, Cord B (L.keep H k) (L.path k) (L.len k)
  mark : ∀ k ∈ H, L.path k (L.len k-1) = L.e k
  ends : ∀ k ∈ H, ∃ a b, a ∉ H ∧ b ∉ H ∧ L.path k 0 = L.e a ∧ L.path k (L.len k) = L.e b ∧
    Alphabet B (L.path k) (L.len k) (Q a k) (Q k b) ∧
    ∀ j, j ≠ a → j ≠ b → Q k j = 0

def Stretch (B : Mat n) (Q : Mat m) (H : Finset (Fin m)) : Prop := ∃ L, Fits B Q H L

namespace Fits
variable {B M : Mat n} {Q : Mat m} {H : Finset (Fin m)} {L : Layout m n}
  {k j : Fin m} (g : Fits B Q H L) (hk : k ∈ H)
include g hk

lemma pending {j} (hj : j ∈ H) (ne : j ≠ k) (i) (hi : i ≤ L.len j) :
    L.path j i ∈ L.keep H k := by
  obtain ⟨x,y,hx,hy,l,r,_⟩ := g.ends j hj
  by_cases u : i = 0
  · rw [u,l]; exact L.member H (fun e => hx (e.symm ▸ hk))
  rcases hi.lt_or_eq with h|h
  · exact .inr ⟨_,hj,ne,i,by omega,h,rfl⟩
  rw [h,r];exact L.member H (fun e => hy (e.symm ▸ hk))

lemma erase (sk : IsSkew B) (sq : IsSkew Q) :
    ∃ ks : List (Fin n), ks.length ≤ 3*(L.len k-2)+1 ∧ Fits (mutateSeq ks B) Q (H.erase k) L := by
  obtain ⟨x,y,hx,hy,l,r,signs,row⟩ := g.ends k hk
  obtain ⟨ks,siz,agree,left,right,zero⟩ := (g.wire k hk).normalize sk signs
  rw [l,g.mark k hk] at left
  rw [r,g.mark k hk] at right
  rw [l,r,g.mark k hk] at zero
  let M := mutateSeq ks B
  have sm : IsSkew M := mutateSeq_isSkew _ sk
  have diag (A : Mat m) (s : IsSkew A) (u) : A u u = 0 := by have := s u u;omega
  have eq (j) : M (L.e k) (L.e j) = Q k j := by
    by_cases jk : j = k
    · subst j;have t := sm (L.e k) (L.e k);rw [diag _ sq];omega
    by_cases jx : j = x
    · subst j;rw [sm,sq];exact congrArg Neg.neg left
    by_cases jy : j = y
    · subst j;exact right
    rw [row j jx jy]
    exact zero _ (L.member H jk) (L.e.injective.ne jx) (L.e.injective.ne jy)
  refine ⟨ks,siz,?_,?_,fun j h => g.mark j (Finset.mem_erase.mp h).2,?_⟩
  · intro i j hi hj
    by_cases e : i = k
    · subst i; exact eq j
    by_cases t : j = k
    · subst j; change M _ _ = _;rw [sm,sq,eq]
    rw [agree (L.member H e) (L.member H t)]
    exact g.core i j (fun h => hi (Finset.mem_erase.mpr ⟨e,h⟩)) (fun h => hj (Finset.mem_erase.mpr ⟨t,h⟩))
  · intro j hj
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
    have c := g.wire j mem
    have inc := g.pending hk mem ne
    obtain ⟨a,b,ha,hb,l',r',_⟩ := g.ends j mem
    refine ⟨c.len,?_,?_,c.inj,fun i hi hi' u => c.fresh i hi hi' (L.mono (Finset.erase_subset _ _) j u),?_,?_⟩
    · rw [l']; exact L.member _ (fun e => ha (e.symm ▸ mem))
    · rw [r']; exact L.member _ (fun e => hb (e.symm ▸ mem))
    · intro i h;rw [agree (inc i h.le) (inc _ h)];exact c.unit i h
    · intro i pi li v act pre post
      have active : Active (L.keep H j) (L.path j) (L.len j) v :=
        act.imp (fun h => L.mono (Finset.erase_subset _ _) j h) id
      by_cases vk : v = L.e k
      · subst v
        change M _ _ = _
        have fresh (a) (ha : a ∉ H) : L.path j i ≠ L.e a := fun e =>
          c.fresh i pi li (e.symm ▸ L.member _ (fun hj => ha (hj.symm ▸ mem)))
        rw [sm,show M (L.e k) (L.path j i) = 0 from zero _ (inc i li.le) (fresh x hx) (fresh y hy),neg_zero]
      have vv : v ∈ L.keep H k := by
        rcases act with (⟨u,_,e⟩|⟨u,hu,_,t⟩)|a
        · exact .inl ⟨u,fun h => vk (e.symm.trans (congrArg L.e h)),e⟩
        · exact .inr ⟨u,(Finset.mem_erase.mp hu).2,(Finset.mem_erase.mp hu).1,t⟩
        · exact .inr ⟨j,mem,ne,a⟩
      rw [agree (inc _ li.le) vv]; exact c.only i pi li v active pre post
  · intro j hj
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
    obtain ⟨a,b,ha,hb,la,lb,sig,rw⟩ := g.ends j mem
    exact ⟨a,b,fun h => ha (Finset.mem_erase.mp h).2, fun h => hb (Finset.mem_erase.mp h).2,
      la,lb,sig.transfer agree (g.pending hk mem ne),rw⟩
end Fits
end QuiverMutation.Seven
