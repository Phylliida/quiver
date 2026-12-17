import QuiverMutation.Plane.Chart
/-! Only the mass (sum of the coordinates in a completion) needs to be
controlled. Negative old roots of height zero cannot be forgotten: every
such label would persist unchanged up to the endpoint. -/
namespace QuiverMutation.Plane
open Matrix ST DyadicDescent
variable {n : ℕ} {U : Mat n} {b b' : Basis n} {sg : Query n} {φ : Fin n → ℝ}
    {x y : Fin n}

lemma mass_smul (k : ℤ) (v : Vec n) : mass (k • v) = k * mass v := by
  simp [mass,Finset.mul_sum]
lemma mass_sub (u v : Vec n) : mass (u-v) = mass u - mass v := by
  simp [mass,Finset.sum_sub_distrib]

namespace Chart
variable (C : Chart U φ)

def Oriented (b : Basis n) : Prop := ∀ i, Nonneg (C.L *ᵥ b.X i)

lemma back (ex : ExactHeight sg φ) (r : Reach U φ sg b) (d : Decreases φ b b')
    (o : C.Oriented b') : C.Oriented b := by
  intro i
  rcases (r.nn ex i).eq_or_lt with h|h
  · rw [d.freeze i h.symm];exact o i
  · exact C.positive r i h

lemma flip_mass (ex : ExactHeight sg φ) (ht : IsUnitri U) (r : Reach U φ sg b)
    (adj : Adj b x y) (le : b.contact U x y = 0 ∨ heights φ b x ≤ heights φ b y)
    (ok : Act.flip.Legal (b.contact U x y)) (d : Decreases φ b (b.perform U x y .flip))
    (o : C.Oriented (b.perform U x y .flip)) :
    mass (C.L *ᵥ (b.perform U x y .flip).X y) ≤ mass (C.L *ᵥ b.X y) := by
  have ne := adj_ne adj
  let c := b.contact U x y
  have hc : 3 ≤ c := ok
  have hl := le.resolve_left (show c ≠ 0 by omega)
  have rb := Reach.next r adj (by change 0 ≤ c;omega) le ok d
  have ind (a j : ℤ) (e : a • (C.L *ᵥ b.X y) + j • (C.L *ᵥ (b.perform U x y .flip).X y) = 0) : j = 0 := by
    have h : j*c = 0 := by
      apply C.indep (r.inv ht) ne (a-j)
      rw [flip_y,mulVec_sub,mulVec_smul,smul_sub,smul_smul] at e
      rw [sub_smul]; unfold c; rw [←e];abel
    exact (mul_eq_zero.mp h).resolve_right (by omega)
  apply mass_order C.skew C.nn (C.roots rb y) (C.roots r y) (o y) (C.back ex r d o y) _ _ ind
  · rw [←C.ev_eq,←C.ev_eq]
    have hp : 0 < heights φ b y := by
      rcases (r.nn ex y).eq_or_lt with z|p
      · exfalso
        have e := d.freeze y z.symm
        have hz := ind (-1) 1 (by rw [←e];simp)
        omega
      · exact p
    have eq : heights φ (b.perform U x y .flip) y = (c:ℝ)*heights φ b x - heights φ b y := by
      simp only [heights,flip_y,ev_sub',ev_smul]; rfl
    have ge : heights φ b y ≤ (c:ℝ)*heights φ b x := by linarith [d.nn y]
    rcases ge.eq_or_lt with e|l
    · change heights φ (b.perform U x y .flip) y < heights φ b y;linarith
    have h := gap_drop (r.nn ex x) hl (by exact_mod_cast hc : (3:ℝ) ≤ c) l
      (C.gap r ht ex ne (by change 0 < c;omega))
    change heights φ (b.perform U x y .flip) y < heights φ b y; linarith
  · rw [C.pair,flip_y,sub_eq_add_neg,←neg_one_smul ℤ (b.X y),bil_lin2l]
    have h : bil (U+Uᵀ) (b.X y) (b.X y) = 2 := (r.inv ht).diag _
    rw [h];change 2 ≤ c*c + -1*2;nlinarith

lemma history (ex : ExactHeight sg φ) (ht : IsUnitri U) (r : Reach U φ sg b) (o : C.Oriented b) (i : Fin n) :
    mass (C.L *ᵥ b.X i) ≤ mass (C.L *ᵥ (start sg).X i) := by
  induction r with
  | init => exact le_rfl
  | @next b x y m prev adj nn le ok dec ih =>
    have old := C.back ex prev dec o
    have ne := adj_ne adj
    have r := Reach.next prev adj nn le ok dec
    apply le_trans _ (ih old)
    have pos (i) : 0 < mass (C.L *ᵥ (b.perform U x y m).X i) :=
      mass_pos (o i) (realRoot_ne_zero C.skew (C.roots r i))
    by_cases ix : i = x
    · subst i; cases m with
      | sub => rw [sub_x ne]
      | flip => rw [flip_x ne]
      | jump k =>
        have delta : 0 ≤ mass (C.L *ᵥ (b.X y - b.X x)) := by
          have h := pos y
          rw [jump_y ne,mulVec_sub,mass_sub] at h;linarith [pos x]
        rw [jump_x ne,mulVec_sub,mulVec_smul,mass_sub,mass_smul]
        exact sub_le_self _ (mul_nonneg (by omega) delta)
    by_cases iy : i = y
    · subst i; cases m with
      | sub =>
        rw [sub_y,mulVec_sub,mulVec_smul,mass_sub,mass_smul]
        exact sub_le_self _ (mul_nonneg nn (mass_pos (old x) (realRoot_ne_zero C.skew (C.roots prev x))).le)
      | flip => exact C.flip_mass ex ht prev adj le ok dec o
      | jump k =>
        rw [jump_y ne,mulVec_sub,mulVec_sub,mass_sub,mass_sub]
        linarith [pos x, mass_pos (old x) (realRoot_ne_zero C.skew (C.roots prev x))]
    rw [same_other _ _ ix iy]

/-- Static size estimate on a completion; no growth factor per move. -/
def Small (J : ℕ) : Prop := ∃ M N : ℤ, 0 ≤ N ∧ N*M ≤ (J:ℤ) ∧
  (∀ i j, |C.L⁻¹ i j| ≤ N) ∧ (∀ i, ∑ j, |C.L j i| ≤ M)

set_option maxHeartbeats 650000 in
lemma boxed (ex : ExactHeight sg φ) (ht : IsUnitri U) (r : Reach U φ sg b)
    (o : C.Oriented b) {J : ℕ} (small : C.Small J) : inBox J b = true := by
  obtain ⟨M,N,hn,hj,hi,hl⟩ := small
  simp only [inBox,decide_eq_true_eq]
  intro i j
  have hm : mass (C.L *ᵥ b.X i) ≤ M := by
    apply le_trans (C.history ex ht r o i); apply le_trans _ (hl i)
    unfold mass; apply Finset.sum_le_sum; intro k _
    simp only [start,orient,mulVec_smul,←col_eq_mulVec_simple,Pi.smul_apply,smul_eq_mul]
    split
    · rw [neg_one_mul];exact neg_le_abs _
    · rw [one_mul];exact le_abs_self _
  have e : b.X i = C.L⁻¹ *ᵥ (C.L *ᵥ b.X i) := by rw [mulVec_mulVec,nonsing_inv_mul _ C.unit,one_mulVec]
  calc |b.X i j| = |(C.L⁻¹ *ᵥ (C.L *ᵥ b.X i)) j| := congrArg (fun v : Vec n => |v j|) e
    _ ≤ ∑ k, |C.L⁻¹ j k * (C.L *ᵥ b.X i) k| := Finset.abs_sum_le_sum_abs (fun k => C.L⁻¹ j k * (C.L *ᵥ b.X i) k) Finset.univ
    _ ≤ ∑ k, N * (C.L *ᵥ b.X i) k := by
      apply Finset.sum_le_sum;intro k _
      rw [abs_mul,abs_of_nonneg (o i k)]; exact mul_le_mul_of_nonneg_right (hi j k) (o i k)
    _ = N * mass (C.L *ᵥ b.X i) := (Finset.mul_sum ..).symm
    _ ≤ J := (mul_le_mul_of_nonneg_left hm hn).trans hj

end Chart
end QuiverMutation.Plane
