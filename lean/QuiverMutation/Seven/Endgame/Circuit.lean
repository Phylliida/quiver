import QuiverMutation.Seven.Endgame.Gauge
namespace QuiverMutation.Seven.Endgame
open FiniteType Wheel
variable {n m : ℕ} {M S : Mat n} {v : ℕ → Fin n} {G : Table}

/-- Chordless from start to finish, with an edge closing the path. -/
structure Loop (m : ℕ) (A : Table) (p : ℕ → ℕ) (d : ℕ) : Prop where
  len : 2 ≤ d
  bd : ∀ i, i ≤ d → p i < m
  inj : ∀ i j, i < j → j ≤ d → p i ≠ p j
  edge : ∀ i, i < d → A (p i) (p (i+1)) ≠ 0
  close : A (p 0) (p d) ≠ 0
  gap : ∀ i j, i+2 ≤ j → j ≤ d → (i ≠ 0 ∨ j ≠ d) → A (p i) (p j) = 0

def tour (A : Table) (p : ℕ → ℕ) (d : ℕ) :=
  ((∀ i < d, 0 < A (p i) (p (i+1))) ∧ 0 < A (p d) (p 0)) ∨
  ((∀ i < d, A (p i) (p (i+1)) < 0) ∧ A (p d) (p 0) < 0)

def tally (A : Table) (p : ℕ → ℕ) (d : ℕ) :=
  (∑ i ∈ Finset.range d, ind (A (p i) (p (i+1)))) + ind (A (p d) (p 0))

variable {p : ℕ → ℕ} {d : ℕ}
lemma loop_rule (sk : IsSkew M) (a : Admissible S M) (c : Loop m (pull M v) p d)
    (inj : ∀ i j, i < m → j < m → v i = v j → i=j) :
    Odd (tally (pull S v) p d) ↔ tour (pull M v) p d := by
  apply tight (f:=v ∘ p) sk a c.len _ c.edge c.gap c.close
  intro i j l h e;exact c.inj i j l h (inj _ _ (c.bd _ (l.le.trans h)) (c.bd _ h) e)

lemma finalize_chord (sk : IsSkew M) (a : Admissible S M) (c : Loop m (pull M v) p d)
    (inj : ∀ i j, i < m → j < m → v i = v j → i=j)
    (path : ∀ i < d, S (v (p i)) (v (p (i+1))) = G (p i) (p (i+1)))
    (ab : |S (v (p d)) (v (p 0))| = |G (p d) (p 0)|)
    (test : Odd (tally G p d) ↔ tour (pull M v) p d) :
    S (v (p d)) (v (p 0)) = G (p d) (p 0) := by
  have r := (loop_rule sk a c inj).trans test.symm
  unfold tally pull at r
  have eq := Finset.sum_congr (s₁:=Finset.range d) rfl fun i h => congrArg ind (path i (Finset.mem_range.mp h))
  rw [eq,Nat.odd_iff,Nat.odd_iff] at r
  let t := ∑ i ∈ Finset.range d, ind (G (p i) (p (i+1)))
  have key (x y : ℤ) (h : |x|=|y|) (w : (t+ind x)%2=1 ↔ (t+ind y)%2=1) : x=y := by
    unfold ind at w;split_ifs at w <;> rw [abs_eq_max_neg,abs_eq_max_neg] at h <;> omega
  exact key _ _ ab r

/-- A cycle through an exterior pivot cannot be mixed. -/
lemma loop_directed (sk : IsSkew M) (a : Thin M S) (c : Loop m (pull M v) p d)
    (inj : ∀ i j, i < m → j < m → v i = v j → i=j) (out : ¬RadAt S (v (p 0))) :
    tour (pull M v) p d := by
  obtain ⟨l,rfl⟩ : ∃ l, d=l+1 := ⟨d-1,by have := c.len;omega⟩
  let f := v ∘ p
  have len := c.len
  have ne (i j) (t : i < j) (u : j ≤ l+1) : f i ≠ f j :=
    fun e => c.inj i j t u (inj _ _ (c.bd _ (t.le.trans u)) (c.bd _ u) e)
  have arc : Arc M (f 0) (fun i => f (i+1)) l := by
    exact ⟨by omega,fun i h => (ne 0 (i+1) (by omega) (by omega)).symm,
      fun i j t u => ne _ _ (by omega) (by omega),fun i h => c.edge (i+1) (by omega),
      fun i j h t => c.gap (i+1) (j+1) (by omega) (by omega) (by omega),
      c.edge 0 (by omega),c.close,fun i h t => c.gap 0 (i+1) (by omega) (by omega) (by omega)⟩
  have b := arc.cycle sk
  apply (loop_rule sk a.adm c inj).mp
  by_contra no;apply out
  have z : Mixed M (rim (f 0) (fun i => f (i+1)) l) := by
    intro g;apply no
    have h : Odd (count S _) := (a.adm.2.2 _ _ b).mpr g
    rw [rim_count] at h
    unfold tally pull;rw [Finset.sum_range_succ',add_comm (Finset.sum _ _) (ind _)]
    exact h
  obtain ⟨x,_,q,s⟩ := blocking_radical a.adm a.sym sk a.psd b z
  obtain ⟨_,r⟩ := a.regular
  exact r.transfer a.sym a.psd q ((s _).mpr ⟨0,rfl⟩)
end QuiverMutation.Seven.Endgame
