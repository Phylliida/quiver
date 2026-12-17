import QuiverMutation.Plane.Mixed
/-! Size of the unperturbed strict cut, measured using the unscaled skew
part of the section kernel. Hence no product-polynomial Liouville estimate. -/
namespace QuiverMutation.Plane
open Matrix ST
variable {n : ℕ} {Q B U : Mat n} {σ : Equiv.Perm (Fin n)} {φ : Fin n → ℝ} {sd : SpectralData Q}
    {k : Fin n → ℤ} {w : Mat n} {A : Axis U φ Q sd}

namespace Slice
variable (S : Slice A k w)

lemma gram (hq : Base Q) (_hk : IsSection Q k) (hw : SecFrame Q k w) :
    let P := ST.colMat fun a => w *ᵥ simple (S.τ a)
    Pᵀ * companion Q * P = companion S.chart.Q := by
  intro P
  rw [S.rel]
  have sk : IsSkew (relabel S.τ (secQ Q k)) := S.rel ▸ S.chart.skew
  have up : UpperLabelled (relabel S.τ (secQ Q k)) := S.rel ▸ S.chart.up
  ext i j
  rw [companion_eq_pos sk up,relabel_apply]
  change ((QuiverMutation.colMat (fun a => w *ᵥ simple (S.τ a)))ᵀ * companion Q * QuiverMutation.colMat (fun a => w *ᵥ simple (S.τ a))) i j = _
  rw [transpose_colMat_mul_mul_apply,hw.2.2]
  unfold secE
  by_cases e : i = j
  · subst j
    have diag : secQ Q k (S.τ i) (S.τ i) = 0 := by have := secQ_skew hq.sk k (S.τ i) (S.τ i);omega
    simp [diag,QuiverMutation.pos]
  · simp [e,S.τ.injective.ne e]

lemma kernel (hq : Base Q) (hk : IsSection Q k) (hw : SecFrame Q k w) (i j : Fin n) :
    kernelAt (companion S.chart.Q) sd.ρ i j = -residue sd *
      project (pF sd) w S.τ i * project (qF sd) w S.τ j := by
  have e := kernel_transport hq.sk hq.up hq.co hq.wi sd (S.gram hq hk hw) (companion_isUnitri _) i j
  simp only [ST.colMat_mulVec_simple] at e;exact e

lemma evaluate (p : Fin n → ℝ) (v : Vec n) :
    ev (project p w S.τ) (S.chart.L *ᵥ v) = ev p (A.L *ᵥ v) := by
  conv_rhs => rw [←S.glue,←mulVec_mulVec,mulVec_eq_sum_simple (ST.colMat _),ev_sum_smul]
  rw [ev_eq_sum_simple];simp only [ST.colMat_mulVec_simple,project]

lemma size_iff {j : Fin n} (M : ℕ) :
    (∑ i, |Row Q k (A.L *ᵥ simple j) i| ≤ (M:ℤ)) ↔
    (∑ i, |((S.chart.L *ᵥ simple j) i:ℝ)| ≤ (M:ℝ)) := by
  rw [←col_eq_mulVec_simple S.chart.L j]
  simp only [S.coord]
  rw [Equiv.sum_comp S.τ (fun a => |(Row Q k (A.L *ᵥ simple j) a:ℝ)|)]
  exact_mod_cast Iff.rfl
end Slice

def Anchored (A : Axis U φ Q sd) (z : Fin n) :=
  A.u * |ev (qF sd) (A.L *ᵥ simple z)| = |ev (pF sd) (A.L *ᵥ simple z)|

lemma strict_mass (hq : Base Q) (A : Axis U φ Q sd) (ht : IsUnitri U)
    (base : Cut sd A.u (fun _ => False) k) (hw : SecFrame Q k w) (S : Slice A k w)
    {z : Fin n} (anchor : Anchored A z) {H : ℝ} (hH : 1 ≤ H)
    (hK : Envelope n H (kernelAt (companion S.chart.Q) sd.ρ))
    (hV : Envelope n H (kernelAt U sd.ρ)) (l : Fin n) :
    ∑ i, |((S.chart.L *ᵥ simple l) i:ℝ)| ≤ 4^n * H^(3*n) := by
  have h := section_rays hq A.hu base hw S.τ
  have hc := residue_pos hq.sk hq.up hq.co hq.wi sd
  have ek := S.kernel hq (cut_section hq base) hw
  have ei := kernel_transport hq.sk hq.up hq.co hq.wi sd A.gram ht
  obtain ⟨i,j,lo,hi,pa⟩ := supporting h hc ek
  obtain ⟨ea,eb⟩ := pq_ne_zero hq.sk hq.up hq.co hq.wi sd (A.roots z)
  have mix := mixed_pair (a := fun s => ev (pF sd) (A.L *ᵥ simple s))
    (b := fun s => ev (qF sd) (A.L *ᵥ simple s)) (z := z) h hK hV hc ek ei ea eb anchor lo hi
  apply area_mass hH hK pa (ST.realRoot_nonneg_or_nonpos S.chart.skew (S.chart.input l))
  rw [area_sum ek, S.evaluate, S.evaluate]
  apply (abs_add_le _ _).trans
  rw [show ∀ t : ℝ, 4*t = (t+t)+(t+t) by intro t;ring]
  exact add_le_add ((abs_sub _ _).trans (add_le_add (mix i l).2 (mix i l).1))
    ((abs_sub _ _).trans (add_le_add (mix j l).1 (mix j l).2))

/-- A choice of independent signs on the frozen roots always admits a
completion small enough for the actual coordinate guard. -/
theorem anchored_atlas (hq : Base Q) (A : Axis (companionAt B σ) φ Q sd) {z : Fin n}
    (anchor : Anchored A z) : Atlas (companionAt B σ) φ (box n (maxAbs B)) := by
  obtain ⟨M,bound⟩ := base_bounds hq A
  let D := D0 n (maxAbs B)
  have hn := pos_of_spectralData sd
  have one : 1 ≤ (D:ℤ) := by exact_mod_cast (show 1 ≤ D by exact_mod_cast M.one)
  obtain ⟨k,base⟩ := cut0 hq sd A.hu
  obtain ⟨w,hw⟩ := secFrame_exists hq.sk hq.up (cut_section hq base)
  obtain ⟨S⟩ := make_slice hq A base hw
  have bu : Entry (companionAt B σ) D := by
    intro i j
    exact_mod_cast companion_max (Q := relabel σ B) one (fun a b =>
      (abs_le_maxAbs B (σ a) (σ b)).trans (Int.ofNat_le.mpr (by unfold D;have := (d_large (β := maxAbs B) hn).2;omega))) i j
  have be : Entry (companion S.chart.Q) D := by
    have hq' (i j) : |S.chart.Q i j| ≤ (D:ℤ) := by
      rw [S.rel,relabel_apply];unfold secQ;split_ifs <;> simpa using bound (S.τ i) (S.τ j)
    intro i j;exact_mod_cast companion_max one hq' i j
  apply atlas_from_one hq A base one bound
  intro j; rw [S.size_iff]
  have h := strict_mass hq A (companion_isUnitri _) base hw S anchor (one_le_pow₀ M.one)
    (envelope M be (companion_isUnitri _) hn) (envelope M bu (companion_isUnitri _) hn) j
  simpa only [M0,H0,D,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using h

end QuiverMutation.Plane
