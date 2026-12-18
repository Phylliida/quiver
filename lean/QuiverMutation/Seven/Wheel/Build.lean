import QuiverMutation.Seven.Wheel.Complement

/-! # Building an occurrence from a core and unmarked strings

Give an upper bound U on the vertices used in the putative occurrence.
At each interior vertex it is enough to check the neighbors within U.
No problem if the ambient matrix has arbitrary other arrows. -/
namespace QuiverMutation.Seven
variable {m n : ℕ} {B : Mat n} {U : Set (Fin n)} {f : ℕ → Fin n} {d : ℕ}

structure StringPath (B : Mat n) (U : Set (Fin n)) (f : ℕ → Fin n) (d : ℕ) : Prop where
  len : 2 ≤ d
  inc : ∀ i, i ≤ d → f i ∈ U
  inj : ∀ i j, i < j → j ≤ d → f i ≠ f j
  unit : ∀ i, i < d → |B (f i) (f (i+1))| = 1
  only : ∀ i, 0 < i → i < d → ∀ x ∈ U, x ≠ f (i-1) → x ≠ f (i+1) → B (f i) x = 0

/-- Endpoints in either order are allowed, using the corresponding traversal signs. -/
structure Build (B : Mat n) (Q : Mat m) (H : Finset (Fin m)) (U : Set (Fin n))
    (e : Fin m → Fin n) (p : Fin m → ℕ → Fin n) (l : Fin m → ℕ) : Prop where
  inc : ∀ i, i ∉ H → e i ∈ U
  inj : ∀ i j, i ∉ H → j ∉ H → e i = e j → i = j
  core : ∀ i j, i ∉ H → j ∉ H → B (e i) (e j) = Q i j
  path : ∀ k ∈ H, StringPath B U (p k) (l k)
  new : ∀ k ∈ H, ∀ i, i ∉ H → ¬Inside (p k) (l k) (e i)
  disj : ∀ k ∈ H, ∀ j ∈ H, j ≠ k → ∀ x, Inside (p k) (l k) x → ¬Inside (p j) (l j) x
  ends : ∀ k ∈ H, ∃ a b, a ∉ H ∧ b ∉ H ∧ p k 0 = e a ∧ p k (l k) = e b ∧
    Alphabet B (p k) (l k) (Q a k) (Q k b) ∧ ∀ j, j ≠ a → j ≠ b → Q k j = 0

lemma Build.stretch {Q : Mat m} {H : Finset (Fin m)} {e : Fin m → Fin n}
    {p : Fin m → ℕ → Fin n} {l : Fin m → ℕ} (b : Build B Q H U e p l) : Stretch B Q H := by
  let v := fun i => if i ∈ H then p i (l i-1) else e i
  have core (i) (h : i ∉ H) : v i = e i := if_neg h
  have inner (i) (h : i ∈ H) : Inside (p i) (l i) (v i) := by
    have := (b.path i h).len
    exact ⟨l i-1,by omega,by omega,(if_pos h).symm⟩
  have inj : Function.Injective v := by
    intro i j eq
    by_cases x : i ∈ H
    · have z := inner i x;rw [eq] at z
      by_cases y : j ∈ H
      · by_contra h; exact b.disj _ x _ y (Ne.symm h) _ z (inner j y)
      rw [core _ y] at z; exact (b.new _ x j y z).elim
    rw [core _ x] at eq
    by_cases y : j ∈ H
    · exact (b.new _ y i x (eq.symm ▸ inner j y)).elim
    exact b.inj _ _ x y (eq.trans (core _ y))
  let L : Layout m n := ⟨⟨v,inj⟩,p,l⟩
  have inc (i) (h : i ∈ H) {x} (mem : Inside (p i) (l i) x) : x ∈ U := by
    obtain ⟨a,_,t,rfl⟩ := mem;exact (b.path i h).inc _ t.le
  have inc' (k) {x} (mem : x ∈ L.keep H k) : x ∈ U := by
    rcases mem with ⟨j,_,rfl⟩|⟨j,h,_,z⟩
    · change v j ∈ U
      by_cases h : j ∈ H
      · exact inc _ h (inner j h)
      rw [core _ h];exact b.inc _ h
    exact inc _ h z
  refine ⟨L,?_,?_,fun k hk => (show v k = _ from if_pos hk).symm,?_⟩
  · intro i j x y;change B (v i) (v j) = _;rw [core _ x,core _ y,b.core i j x y]
  · intro k hk
    have a := b.path k hk
    obtain ⟨x,y,hx,hy,t,z,_⟩ := b.ends k hk
    refine ⟨a.len,.inl ⟨x,fun e => hx (e.symm ▸ hk),(core _ hx).trans t.symm⟩,
      .inl ⟨y,fun e => hy (e.symm ▸ hk),(core _ hy).trans z.symm⟩,a.inj,?_,a.unit,?_⟩
    · intro i u w mem
      have m : Inside (p k) (l k) (p k i) := ⟨i,u,w,rfl⟩
      rcases mem with ⟨j,ne,q⟩|⟨j,h,ne,q⟩
      · change v j = p k i at q
        rw [←q] at m
        by_cases h : j ∈ H
        · exact b.disj _ hk _ h ne _ m (inner j h)
        rw [core _ h] at m;exact b.new _ hk _ h m
      exact b.disj _ hk _ h ne _ m q
    intro i u w x mem; exact a.only _ u w x (mem.elim (inc' _) (inc k hk))
  · intro k hk;obtain ⟨i,j,u,w,x,y,a,h⟩ := b.ends k hk
    exact ⟨i,j,u,w,x.trans (core _ u).symm,y.trans (core _ w).symm,a,h⟩
end QuiverMutation.Seven
