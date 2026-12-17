import QuiverMutation.TwoPages.Grid
import QuiverMutation.Plane.AreaBound

/-! §4: choose the two eigenrows as a column and a signed row of the
transported adjugate. The normalizing product can then be read off from
two diagonal entries, even after changing the hidden basis. -/
namespace QuiverMutation.TwoPages
open Plane Matrix
variable {n : ℕ} {Q U L : Mat n} {sd : SpectralData Q} {a : Fin n}

noncomputable def line (U : Mat n) (a : Fin n) (r t : ℝ) (i : Fin n) : ℝ :=
  let K := kernelAt U r
  K i a + t * ((if SignType.sign (K a a) = -1 then (-1:ℝ) else 1) * K a i)

/-- Simultaneous transport, before the grid point is chosen. -/
structure Family (U : Mat n) (a : Fin n) (sd : SpectralData Q) where
  L : Mat n
  gram : Lᵀ * companion Q * L = U
  roots : ∀ i, IsRealRoot (cartan Q) (L *ᵥ simple i)
  u : ℝ
  hu : 0 < u
  c : ℝ
  hc : 0 < c
  norm : c^2 * u = residue sd * |kernelAt U sd.ρ a a|
  row : ∀ t v, ev (line U a sd.ρ t) v = c * ev (phiU sd (u*t)) (L *ᵥ v)

theorem family (hq : Base Q) (sd : SpectralData Q) (tr : IsTransport Q U L)
    (ht : IsUnitri U) (a : Fin n) : Nonempty (Family U a sd) := by
  let p := ev (pF sd) (L *ᵥ simple a)
  let q := ev (qF sd) (L *ᵥ simple a)
  have hr := residue_pos hq.sk hq.up hq.co hq.wi sd
  obtain ⟨hp,hq'⟩ := pq_ne_zero hq.sk hq.up hq.co hq.wi sd (tr.2.1 a)
  obtain ⟨s,ss,u,c,hu,hc,huq,e⟩ := factors hr hp hq'
  have gram : (s • L)ᵀ * companion Q * (s • L) = U := by
    rw [transpose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,ss,one_smul,tr.1]
  refine ⟨⟨s • L,gram,?_,u,hu,c,hc,?_,?_⟩⟩
  · intro i; rw [Matrix.smul_mulVec]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one ss with h|h
    · rw [h,one_smul];exact tr.2.1 i
    · rw [h,neg_one_smul];exact (tr.2.1 i).neg (isCartanLike_cartan hq.sk)
  · have f : residue sd * q = c * (s:ℝ) := by
      have v := e 1 0
      simp only [mul_zero,mul_one,zero_sub,mul_neg,neg_mul,add_zero] at v
      exact neg_injective v
    have g : residue sd * |q| = c := by
      have h := congrArg abs f
      rw [abs_mul,abs_mul,abs_of_pos hc,abs_of_pos hr] at h
      rcases Int.eq_one_or_neg_one_of_mul_eq_one ss with v|v <;> simpa [v] using h
    rw [kernel_transport hq.sk hq.up hq.co hq.wi sd tr.1 ht]
    change c^2 * u = _ * |-residue sd * p * q|
    change u*|q| = |p| at huq
    rw [abs_mul,abs_mul,abs_neg,abs_of_pos hr,←huq,←g];ring
  · intro t v
    have eq (i) : line U a sd.ρ t i = c * ev (phiU sd (u*t)) ((s • L) *ᵥ simple i) := by
      simp only [line,kernel_transport hq.sk hq.up hq.co hq.wi sd tr.1 ht,Matrix.smul_mulVec,ev_smul,ev_phiU]
      convert e (ev (pF sd) (L *ᵥ simple i)) (t * ev (qF sd) (L *ᵥ simple i)) using 1 <;> ring
    rw [ev_eq_sum_simple,mulVec_eq_sum_simple,ev_sum_smul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [eq];ring

noncomputable def Family.axis (F : Family U a sd) (ht : IsUnitri U) {t : ℝ} (hp : 0 < t) :
    Axis U (line U a sd.ρ t) Q sd :=
  ⟨F.L,det_isUnit_of_gram (companion_isUnitri _) ht F.gram, F.gram,F.roots,F.u*t,
   mul_pos F.hu hp,F.c,F.hc,F.row t⟩

end QuiverMutation.TwoPages
