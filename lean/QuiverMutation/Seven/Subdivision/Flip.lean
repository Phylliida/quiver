import QuiverMutation.Seven.Subdivision.Leaves

namespace QuiverMutation.Seven
open Patterns FiniteType
variable {n m : ℕ} {B : Mat n} {Q : Mat m} {H : Finset (Fin m)} {z : Fin n} {L : Layout m n}

lemma Pole.away (h : Pole B z) (sk : IsSkew B) {i j} (iz : i ≠ z) (jz : j ≠ z) :
    mutate z B i j = B i j := mutate_apply_of_same sk iz jz
  (h.imp (fun a => ⟨a i,a j⟩) (fun a => ⟨a i,a j⟩))

lemma Pole.back (h : Pole B z) : Pole (mutate z B) z := by
  rcases h with a|a
  · exact .inr fun j => by rw [mutate_apply_k_left];exact neg_nonpos.mpr (a j)
  exact .inl fun j => by rw [mutate_apply_k_left];exact neg_nonneg.mpr (a j)

lemma Slim.after_pole (t : Slim B z) : Slim (mutate z B) z := by
  intro i j k;simpa only [mutate_apply_k_left, neg_ne_zero] using t i j k

lemma Pole.exchange (h : Pole B z) (sk : IsSkew B) {f : ℕ → Fin n} {d} {V}
    (c : Cord B V f d) (left : f 0 ≠ z) (right : f d ≠ z) :
    Cord (mutate z B) V f d ∧ ∀ v, Seen (mutate z B) f d v ↔ Seen B f d v := by
  by_cases inside : Inside f d z
  · obtain ⟨i,l,u,rfl⟩ := inside
    have a := c.unit (i-1) (by omega);rw [show i-1+1=i by omega,sk] at a
    have b := c.unit i u
    have e : B (f (i-1)) (f i) = -B (f i) (f (i+1)) := by
      rw [sk]
      rcases h with w|w <;> have := w (f (i-1)) <;> have := w (f (i+1)) <;>
        rcases isUnit_sign a with g|g <;> rcases isUnit_sign b with q|q <;> omega
    exact ⟨c.flip sk l u e,c.flip_seen sk l u e⟩
  have diff (i) (u : i ≤ d) : f i ≠ z := by
    intro e;by_cases p : i = 0
    · rw [p] at e;exact left e
    rcases u.lt_or_eq with l|l
    · exact inside ⟨i,by omega,l,e⟩
    rw [l] at e;exact right e
  have q (i) (u : i < d) := h.away sk (diff i u.le) (diff (i+1) u)
  refine ⟨⟨c.len,c.left,c.right,c.inj,c.fresh,fun i l => by rw [q i l,c.unit _ l],?_⟩,?_⟩
  · intro i l t j a u v
    have e := c.only _ l t j a u v
    by_cases y : j = z
    · subst j;rw [mutate_apply_k_right,e,neg_zero]
    rw [h.away sk (diff _ t.le) y,e]
  intro s;unfold Seen;exact exists_congr fun i => and_congr_right fun l => by rw [q i l]

lemma Fits.flip_other (a : Fits B Q H L) (sk : IsSkew B) (pole : Pole B z)
    (off : ∀ i, i ∉ H → L.e i ≠ z) : Fits (mutate z B) Q H L := by
  have clear (i) (u : i ∈ H) : L.path i 0 ≠ z ∧ L.path i (L.len i) ≠ z := by
    obtain ⟨x,y,hx,hy,l,r,_⟩ := a.ends i u
    rw [l,r];exact ⟨off x hx,off y hy⟩
  have w (i) (u : i ∈ H) := pole.exchange sk (a.wire i u) (clear i u).1 (clear i u).2
  refine ⟨fun i j u v => (pole.away sk (off i u) (off j v)).trans (a.core i j u v),
    fun i u => (w i u).1,a.mark,?_⟩
  intro i u;obtain ⟨x,y,hx,hy,l,r,s,p⟩ := a.ends i u
  exact ⟨x,y,hx,hy,l,r,fun v => ((w i u).2 v).trans (s v),p⟩

lemma Fits.leaf (a : Fits B Q H L) (sk : IsSkew B) (sq : IsSkew Q)
    {i} (hi : i ∉ H) (pole : Pole B (L.e i)) (sl : Slim B (L.e i)) : LeafOK Q H i := by
  refine ⟨hi,(a.slim sk sq hi sl).bound,?_⟩
  exact pole.imp (fun h j u => by rw [←a.core _ _ hi u];exact h _) (fun h j u => by rw [←a.core _ _ hi u];exact h _)

lemma Fits.flip_leaf (a : Fits B Q H L) (sk : IsSkew B) (sq : IsSkew Q) (socket : Sockets Q H)
    {i} (hi : i ∉ H) (pole : Pole B (L.e i)) (clear : ∀ j ∈ H, Q i j = 0) :
    Fits (mutate (L.e i) B) (switchAt Q i) H L := by
  have endx (k) (u : k ∈ H) : L.path k 0 ≠ L.e i ∧ L.path k (L.len k) ≠ L.e i := by
    obtain ⟨x,y,hx,hy,l,r,_,e⟩ := a.ends k u
    obtain ⟨p,q,_,_,ne,m,t,_⟩ := socket k u
    have d : p ≠ i := by rintro rfl;rw [clear _ u,abs_zero] at m;omega
    have f : q ≠ i := by rintro rfl;rw [sq,clear _ u,neg_zero,abs_zero] at t;omega
    have b : p = x ∨ p = y := by by_contra! h; rw [sq,e _ h.1 h.2,neg_zero,abs_zero] at m;omega
    have c : q = x ∨ q = y := by by_contra! h;rw [e _ h.1 h.2,abs_zero] at t;omega
    rw [l,r]; exact ⟨L.e.injective.ne (by grind),L.e.injective.ne (by grind)⟩
  have w (k) (u : k ∈ H) := pole.exchange sk (a.wire k u) (endx k u).1 (endx k u).2
  refine ⟨?_,fun k u => (w k u).1,a.mark,?_⟩
  · intro x y hx hy
    unfold switchAt;split
    next h =>
      rcases h with rfl|rfl
      · rw [mutate_apply_k_left,a.core _ _ hx hy]
      · rw [mutate_apply_k_right,a.core _ _ hx hy]
    next h =>
      push Not at h;rw [pole.away sk (L.e.injective.ne h.1) (L.e.injective.ne h.2),a.core _ _ hx hy]
  intro k u;obtain ⟨x,y,hx,hy,l,r,s,p⟩ := a.ends k u
  have q := endx k u;rw [l,r] at q
  have ik : k ≠ i := fun e => hi (e ▸ u)
  refine ⟨x,y,hx,hy,l,r,?_,?_⟩
  · simp only [switchAt,ik,or_false,if_false,
      show x ≠ i from fun a => q.1 (congrArg L.e a),show y ≠ i from fun a => q.2 (congrArg L.e a)]
    exact fun v => ((w k u).2 v).trans (s v)
  intro j g f;unfold switchAt;rw [p _ g f];simp
end QuiverMutation.Seven
