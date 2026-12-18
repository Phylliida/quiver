import QuiverMutation.AffClass.Converse

/-! # An obstruction to periodicity on an affine subquiver

Let `U` denote the triangular Euler matrix, `z` a row from an outside
vertex, and `p,q` the positive and negative parts of the contact at each
vertex just before its firing. With vectors written as columns, a full
round satisfies `z = Uᵀp - q` and `z' = -Up + q`. Against a positive
null root the charge can only increase. Equality over a return implies
that the sum of the `p`'s is null, forcing the initial charge to be zero.
No spectral or cluster-category results enter this argument. -/
namespace QuiverMutation.Seven
open AffClass Matrix
variable {n : ℕ} {U : Mat n} {z z' δ : Vec n}

/-- Deliberately weaker than a legal sequence of firings. -/
def Sweep (U : Mat n) (z z' : Vec n) : Prop := ∃ p q : Vec n,
  (∀ i, 0 ≤ q i) ∧ z = Uᵀ *ᵥ p - q ∧ z' = q - U *ᵥ p

structure NullLine (U : Mat n) (δ : Vec n) : Prop where
  pos : ∀ i, 0 < δ i
  null : (U + Uᵀ) *ᵥ δ = 0
  line : ∀ x, (U + Uᵀ) *ᵥ x = 0 → ∃ c : ℤ, x = c • δ

lemma nullLine_affine {B : Mat n} (sk : IsSkew B) (up : UpperLabelled B)
    (conn : QuiverMutation.IsConnected B) (aff : IsAffOrient B) :
    ∃ δ, NullLine (companion B) δ := by
  have ps := psd_of_isAffOrient aff
  obtain ⟨Y,hy,σ,e⟩ := aff
  refine ⟨fun i => Y.delta n (σ.symm i),fun i => AffFamily.delta_pos hy _,?_,?_⟩
  · rw [←cartan_eq_companion_add sk up, radical_eq sk conn ps hy e]
    exact ⟨1,by rw [one_smul]⟩
  · intro x;rw [←cartan_eq_companion_add sk up, radical_eq sk conn ps hy e]; exact id

lemma NullLine.balance (h : NullLine U δ) (p : Vec n) :
    δ ⬝ᵥ (U *ᵥ p) + δ ⬝ᵥ (Uᵀ *ᵥ p) = 0 := by
  rw [←dotProduct_add,←add_mulVec,dotProduct_mulVec,←mulVec_transpose,
    transpose_add,transpose_transpose,add_comm Uᵀ U,h.null,zero_dotProduct]

lemma Sweep.charge (h : NullLine U δ) (s : Sweep U z z') :
    δ ⬝ᵥ z ≤ δ ⬝ᵥ z' ∧ (δ ⬝ᵥ z = δ ⬝ᵥ z' →
    ∃ p : Vec n, (U + Uᵀ) *ᵥ p = z - z' ∧ δ ⬝ᵥ (Uᵀ *ᵥ p) = δ ⬝ᵥ z) := by
  obtain ⟨p,q,hq,rfl,rfl⟩ := s
  have pos : ∀ i ∈ Finset.univ, 0 ≤ δ i * q i := fun i _ => mul_nonneg (h.pos i).le (hq i)
  have nn : 0 ≤ δ ⬝ᵥ q := Finset.sum_nonneg pos
  have bal := h.balance p
  simp only [dotProduct_sub]
  refine ⟨by linarith,fun e => ?_⟩
  have ze : δ ⬝ᵥ q = 0 := by linarith
  have zq : q = 0 := by
    funext i
    exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg pos).mp ze i (Finset.mem_univ _))).resolve_left
      (h.pos i).ne'
  refine ⟨p,?_,by rw [ze,sub_zero]⟩
  rw [add_mulVec,zq]; abel

theorem NullLine.period (h : NullLine U δ) (x : ℕ → Vec n) (t : ℕ)
    (steps : ∀ j < t, Sweep U (x j) (x (j+1))) :
    δ ⬝ᵥ x 0 ≤ δ ⬝ᵥ x t ∧ (δ ⬝ᵥ x 0 = δ ⬝ᵥ x t →
    ∃ p : Vec n, (U+Uᵀ) *ᵥ p = x 0 - x t ∧ δ ⬝ᵥ (Uᵀ *ᵥ p) = (t:ℤ) * (δ ⬝ᵥ x 0)) := by
  induction t with
  | zero => exact ⟨le_rfl,fun _ => ⟨0,by simp,by simp⟩⟩
  | succ t ih =>
    obtain ⟨l,f⟩ := ih fun j hj => steps j (by omega)
    obtain ⟨r,g⟩ := (steps t (by omega)).charge h
    refine ⟨l.trans r,fun e => ?_⟩
    have mid := l.antisymm (r.trans e.ge)
    obtain ⟨p,hp,ep⟩ := f mid
    obtain ⟨q,hq,eq⟩ := g (mid.symm.trans e)
    refine ⟨p+q,?_,?_⟩
    · rw [mulVec_add,hp,hq]; abel
    · rw [mulVec_add,dotProduct_add,ep,eq,←mid,Nat.cast_succ]; ring

/-- A periodic contact against a connected affine quiver has zero charge. -/
theorem periodic_orthogonal (h : NullLine U δ) (x : ℕ → Vec n) {t : ℕ} (ht : 0 < t)
    (steps : ∀ j < t, Sweep U (x j) (x (j+1))) (ret : x t = x 0) : δ ⬝ᵥ x 0 = 0 := by
  obtain ⟨p,hp,e⟩ := (h.period x t steps).2 (by rw [ret])
  rw [ret,sub_self] at hp
  obtain ⟨c,rfl⟩ := h.line p hp
  have bal := h.balance δ
  have eq : δ ⬝ᵥ (Uᵀ *ᵥ δ) = δ ⬝ᵥ (U *ᵥ δ) := by
    rw [mulVec_transpose,dotProduct_comm,←dotProduct_mulVec]
  have z : δ ⬝ᵥ (Uᵀ *ᵥ δ) = 0 := by linarith
  rw [mulVec_smul,dotProduct_smul,z,smul_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (by omega)
end QuiverMutation.Seven
