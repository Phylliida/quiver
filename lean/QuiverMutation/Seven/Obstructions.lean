import QuiverMutation.Seven.Induced

/-! # Short witnesses for the two rooted obstructions

`Outside` is a negative test for the finite-or-affine mutation classes.
The two examples use 0-based labels, and decision procedures only for
finite comparisons of explicit integer matrix entries. -/
namespace QuiverMutation.Seven
open FiniteType
variable {n m : ℕ} {B : Mat n} {Q : Mat m}

/-- Failure of the all-mutants criterion. -/
def Outside (B : Mat n) : Prop := ¬ Everywhere B

lemma Outside.pull {B' : Mat n} (bad : Outside B') (ks : List (Fin n))
    (e : mutateSeq ks B = B') : Outside B := fun h => bad (e ▸ h.mutations ks)

theorem Outside.lift (bad : Outside Q) (hm : 0 < m) (ks : List (Fin n))
    {f : Fin m → Fin n} (hf : Function.Injective f) (eq : (mutateSeq ks B).submatrix f f = Q) :
    Outside B := fun h => no_induced (h.mutations ks) hf hm bad eq

theorem Outside.not_affine (bad : Outside B) (sk : IsSkew B) (co : IsConnected B)
    (hn : 0 < n) : ¬ AffineClass B := fun a => bad ((affine_iff_everywhere sk co hn).mp a).1

theorem Outside.not_twoFinite (bad : Outside B) (sk : IsSkew B) (co : IsConnected B)
    (hn : 0 < n) : ¬ TwoFinite B := by
  intro t
  obtain ⟨Q,sq,up,pd,h⟩ := (twoFinite_iff_acyclicPD sk).mp t
  apply bad
  apply (everywhere_iff sk co hn).mpr
  refine ⟨Q,sq,up,?_,h⟩
  intro x;by_cases z : x = 0
  · simp [z,bil]
  · exact (pd x z).le

lemma outside_double_triangle (sk : IsSkew B) {a b c i j : Fin n}
    (t : 0 < B a b ∧ 0 < B b c ∧ 0 < B a c) (d : 1 < |B i j|) : Outside B := by
  intro h
  obtain ⟨S,g⟩ := h B ⟨[],1,rfl⟩
  have ne {u v} (h : 0 < B u v) : u ≠ v := by rintro rfl;have := sk u u;omega
  obtain ⟨ha,hb,hc⟩ := t
  have hw := tri_chordless (B := B) (ne ha) (ne hb) (ne hc) ha.ne' hb.ne' (by rw [sk];omega)
  have mix : Mixed B ![a,b,c] := by intro or; rcases tri_signs or with g|g <;> have := sk a c <;> omega
  exact d.not_ge (g.unit sk hw mix i j)

lemma outside_two_triangles (sk : IsSkew B) {a b c i j k : Fin n}
    (t : 0 < B a b ∧ 0 < B b c ∧ 0 < B a c) (u : 0 < B i j ∧ 0 < B j k ∧ 0 < B i k)
    (distinct : i ≠ a ∧ i ≠ b ∧ i ≠ c) : Outside B := by
  intro h
  obtain ⟨S,g⟩ := h B ⟨[],1,rfl⟩
  have tri {x y z} (t : 0 < B x y ∧ 0 < B y z ∧ 0 < B x z) :
      IsChordlessCycle B ![x,y,z] ∧ Mixed B ![x,y,z] := by
    have ne {u v} (h : 0 < B u v) : u ≠ v := by rintro rfl;have := sk u u;omega
    obtain ⟨ha,hb,hc⟩ := t
    refine ⟨tri_chordless (ne ha) (ne hb) (ne hc) ha.ne' hb.ne' (by rw [sk];omega),?_⟩
    intro or;rcases tri_signs or with g|g <;> have := sk x z <;> omega
  obtain ⟨r,e⟩ := g.same sk (tri u).1 (tri u).2 (tri t).1 (tri t).2 0
  fin_cases r
  · exact distinct.1 e.symm
  · exact distinct.2.1 e.symm
  · exact distinct.2.2 e.symm

/-- The two possible signs on each leaf are independent. -/
def fork (a b : ℤ) : Mat 5 :=
  !![0,2,-1,0,0; -2,0,1,0,0; 1,-1,0,a,b; 0,0,-a,0,0; 0,0,-b,0,0]

private lemma badFork : Outside (fork 1 1) := by
  let B := fork 1 1
  let ks : List (Fin 5) := [3,2,0]
  apply Outside.pull (B' := mutateSeq ks B) _ ks rfl
  refine outside_two_triangles (a := 2) (b := 1) (c := 0) (i := 3) (j := 1) (k := 4)
    (mutateSeq_isSkew ks (by decide +kernel : IsSkew (fork 1 1))) ?_ ?_ ?_
  all_goals decide +kernel

theorem fork_outside {a b : ℤ} (ha : |a| = 1) (hb : |b| = 1) : Outside (fork a b) := by
  have unit {x : ℤ} (hx : |x| = 1) : x = 1 ∨ x = -1 := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h] at hx;omega
    rw [abs_of_nonpos h] at hx;omega
  rcases unit ha with rfl|rfl <;> rcases unit hb with rfl|rfl
  · exact badFork
  · exact badFork.pull [4] (by decide +kernel)
  · exact badFork.pull [3] (by decide +kernel)
  · exact badFork.pull [3,4] (by decide +kernel)

/-- A shortest return via one additional vertex; the two triangles are
cyclic and share an edge. -/
def shortReturn : Mat 6 :=
  !![0,2,-1,0,0,0; -2,0,1,0,0,0; 1,-1,0,1,-1,0; 0,0,-1,0,1,-1;
     0,0,1,-1,0,1; 0,0,0,1,-1,0]

theorem shortReturn_outside : Outside shortReturn := by
  let ks : List (Fin 6) := [2,0,1]
  apply Outside.pull (B' := mutateSeq ks shortReturn) _ ks rfl
  refine outside_double_triangle (a := 4) (b := 5) (c := 3) (i := 2) (j := 0)
    (mutateSeq_isSkew ks (by decide +kernel : IsSkew shortReturn)) ?_ ?_
  all_goals decide +kernel
end QuiverMutation.Seven
