import QuiverMutation.Seven.MAWheel

/-! # The actual vertices used by a stretched template

No condition on values of a path after its stated length is necessary.
Transport may be along a map only defined injectively on the footprint. -/
namespace QuiverMutation.Seven
open Patterns
variable {n m r : ℕ} {B : Mat n} {M : Mat m} {Q : Mat r} {H : Finset (Fin r)}
  {L : Layout r n}

def Layout.used (L : Layout r n) (H : Finset (Fin r)) : Set (Fin n) :=
  {x | (∃ i, L.e i = x) ∨ ∃ i ∈ H, Inside (L.path i) (L.len i) x}

lemma Layout.base (L : Layout r n) (H) (i) : L.e i ∈ L.used H := .inl ⟨i,rfl⟩

lemma Layout.used_of_keep {i x} (mem : x ∈ L.keep H i) : x ∈ L.used H := by
  rcases mem with ⟨j,_,rfl⟩|⟨j,h,_,p⟩
  · exact L.base H j
  · exact .inr ⟨_,h,p⟩

lemma Fits.used_path (g : Fits B Q H L) {i} (hi : i ∈ H) (j) (hj : j ≤ L.len i) :
    L.path i j ∈ L.used H := by
  rcases (g.wire _ hi).atPath _ hj with h|h
  · exact Layout.used_of_keep h
  exact .inr ⟨_,hi,h⟩

lemma Fits.transport (g : Fits B Q H L) (u : Fin n → Fin m)
    (inj : Set.InjOn u (L.used H))
    (eq : ∀ i ∈ L.used H, ∀ j ∈ L.used H, M (u i) (u j) = B i j) : Stretch M Q H := by
  let e : Fin r ↪ Fin m := ⟨fun i => u (L.e i),fun {_ _} p =>
    L.e.injective (inj (L.base H _) (L.base H _) p)⟩
  let F : Layout r m := ⟨e,fun k a => u (L.path k a),L.len⟩
  have keep {k y} (h : y ∈ F.keep H k) : ∃ x ∈ L.keep H k, u x = y := by
    rcases h with ⟨i,h,rfl⟩|⟨i,hi,h,t,p,q,rfl⟩
    · exact ⟨_,L.member _ h,rfl⟩
    exact ⟨_,.inr ⟨_,hi,h,t,p,q,rfl⟩,rfl⟩
  have adj {k} (hk : k ∈ H) (a) (l : a < L.len k) :
      M (F.path k a) (F.path k (a+1)) = B (L.path k a) (L.path k (a+1)) :=
    eq _ (g.used_path hk _ l.le) _ (g.used_path hk _ l)
  refine ⟨F,fun i j hi hj => (eq _ (L.base _ i) _ (L.base _ j)).trans (g.core _ _ hi hj),?_,
    fun k hk => congrArg u (g.mark _ hk),?_⟩
  · intro k hk
    obtain ⟨x,y,hx,hy,a,b,_,_⟩ := g.ends k hk
    have c := g.wire k hk
    have inc := g.used_path hk
    have sub (i j) (li : i ≤ L.len k) (lj : j ≤ L.len k) (d : L.path k i ≠ L.path k j) :
        F.path k i ≠ F.path k j := fun h => d (inj (inc _ li) (inc _ lj) h)
    refine ⟨c.len,?_,?_,fun i j h l => sub i j (h.le.trans l) l (c.inj i j h l),?_,
      fun i l => (congrArg abs (adj hk _ l)).trans (c.unit _ l),?_⟩
    · exact .inl ⟨x,fun h => hx (h.symm ▸ hk),congrArg u a.symm⟩
    · exact .inl ⟨y,fun h => hy (h.symm ▸ hk),congrArg u b.symm⟩
    · intro i p q h
      obtain ⟨v,hv,d⟩ := keep h
      exact c.fresh i p q ((inj (Layout.used_of_keep hv) (inc _ q.le) d) ▸ hv)
    · intro i p q y act l r
      obtain ⟨z,hz,rfl⟩ : ∃ z, Active (L.keep H k) (L.path k) (L.len k) z ∧ u z = y := by
        rcases act with h|⟨j,m,t,rfl⟩
        · obtain ⟨v,hv,rfl⟩ := keep h;exact ⟨_,.inl hv,rfl⟩
        exact ⟨_,.inr ⟨j,m,t,rfl⟩,rfl⟩
      have uz : z ∈ L.used H :=
        hz.elim Layout.used_of_keep (fun h => .inr ⟨_,hk,h⟩)
      exact (eq _ (inc _ q.le) _ uz).trans (c.only _ p q z hz
        (fun h => l (congrArg u h)) (fun h => r (congrArg u h)))
  · intro k hk
    obtain ⟨x,y,hx,hy,a,b,s,z⟩ := g.ends k hk
    refine ⟨x,y,hx,hy,congrArg u a,congrArg u b,?_,z⟩
    intro v;rw [←s];unfold Seen
    exact exists_congr fun i => and_congr_right fun l => by rw [adj hk i l]

lemma Fits.pull (g : Fits B Q H L) {u : Fin m → Fin n} (hm : 0 < m)
    (inc : L.used H ⊆ Set.range u) : Stretch (B.submatrix u u) Q H := by
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have back (i) (h : i ∈ L.used H) : u (Function.invFun u i) = i := Function.invFun_eq (inc h)
  apply g.transport (Function.invFun u)
  · intro i hi j hj h;exact (back _ hi).symm.trans ((congrArg u h).trans (back _ hj))
  · intro i hi j hj;rw [Matrix.submatrix_apply,back _ hi,back _ hj]

lemma Stretch.push {u : Fin m → Fin n} (hu : Function.Injective u)
    (h : Stretch (B.submatrix u u) Q H) : Stretch B Q H := by
  obtain ⟨L,g⟩ := h
  exact g.transport u hu.injOn (fun _ _ _ _ => rfl)

lemma Patterns.Forbidden.push {u : Fin m → Fin n} (hu : Function.Injective u)
    (h : Forbidden (B.submatrix u u)) : Forbidden B := by
  rcases h with ⟨a,b,c,f⟩|f
  · exact .inl ⟨_,_,_,f.push hu⟩
  exact .inr (f.push hu)
end QuiverMutation.Seven
