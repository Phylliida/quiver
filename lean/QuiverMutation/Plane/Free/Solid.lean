import QuiverMutation.Plane.Free.GoodHeight
/-! Every Weyl translate of the vector has one sign. This is true of
division gaps as well as real roots, by integral Kronecker strings. -/
namespace QuiverMutation.Plane.Free
open Matrix ST Finset DyadicDescent
variable {n : ℕ} {Q : Mat n} {v w : Vec n} {sd : SpectralData Q} {u : ℝ}

def Solid (Q : Mat n) (x : Vec n) : Prop := x ≠ 0 ∧
  ∀ A, IsW (cartan Q) A → Nonneg (A *ᵥ x) ∨ Nonpos (A *ᵥ x)

lemma solid_root (h : Base Q) (hv : IsRealRoot (cartan Q) v) : Solid Q v :=
  ⟨realRoot_ne_zero h.sk hv,fun _ A => ST.realRoot_nonneg_or_nonpos h.sk (A.isRealRoot hv)⟩

lemma solid_diff (h : Base Q) (hv : IsRealRoot (cartan Q) v) (hw : IsRealRoot (cartan Q) w)
    (ne : v ≠ w) (pair : bil (cartan Q) v w = 2) : Solid Q (w-v) := by
  refine ⟨sub_ne_zero.mpr ne.symm,fun A a => ?_⟩
  by_contra bad
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬ Nonneg (A *ᵥ (w-v)) from fun t => bad (.inl t))
  obtain ⟨j,hj⟩ := not_forall.mp (show ¬ Nonpos (A *ᵥ (w-v)) from fun t => bad (.inr t))
  let k := (A *ᵥ v) i |>.natAbs
  let l := (A *ᵥ v) j |>.natAbs
  let m := k+l+1
  have lb : -(m:ℤ) < (A *ᵥ v) i := by unfold m k;omega
  have ub : (A *ᵥ v) j < (m:ℤ) := by unfold m l;omega
  have li : (A *ᵥ (w-v)) i ≤ -1 := by omega
  have lj : 1 ≤ (A *ᵥ (w-v)) j := by omega
  have x := (kron_string (isCartanLike_cartan h.sk) hv hw pair m).1
  rcases ST.realRoot_nonneg_or_nonpos h.sk (a.isRealRoot x) with p|p
  · have z := p j
    rw [mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at z
    linarith only [z,ub,mul_le_mul_of_nonneg_left lj (Int.natCast_nonneg m)]
  · have z := p i
    rw [mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at z
    linarith only [z,lb,mul_le_mul_of_nonneg_left li (Int.natCast_nonneg m)]

lemma one_term {M : Mat n} {x : Vec n} {f : Fin n → ℝ} (nn : Nonneg x) (ne : x ≠ 0)
    (pos : ∀ i, 0 < ev f (M *ᵥ simple i)) : ∃ i, ev f (M *ᵥ simple i) ≤ ev f (M *ᵥ x) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have one : (1:ℝ) ≤ x i := by exact_mod_cast (show (1:ℤ) ≤ x i by have := nn i;change x i ≠ 0 at hi;omega)
  refine ⟨i,?_⟩
  rw [mulVec_eq_sum_simple M x,ev_sum_smul]
  exact (le_mul_of_one_le_left (pos i).le one).trans (single_le_sum (f:=fun a => (x a : ℝ) * ev f (M *ᵥ simple a))
    (fun a _ => mul_nonneg (by exact_mod_cast nn a) (pos a).le) (mem_univ i))

lemma Solid.height (hv : Solid Q v) (hq : Base Q) (hu : 0 < u) (cl : Clear sd u) :
    floorH n sd.ρ * u ≤ residue sd * (u * ev (qF sd) v - ev (pF sd) v)^2 := by
  have gen : ∀ x, tu sd x ≠ u := by
    intro x eq;have z := cl x;rw [eq,sub_self,abs_zero] at z;exact (not_le.mpr (sep_pos sd)) z
  obtain ⟨k,M,_,_,fr,pos,_⟩ := axis_chamber hq.sk hq.up hq.co hq.wi sd hu gen
  obtain ⟨A,hw,_,inv⟩ := fr.1.exists_inv (isCartanLike_cartan hq.sk)
  have same : M *ᵥ (A *ᵥ v) = v := by rw [mulVec_mulVec,inv,one_mulVec]
  have nz : A *ᵥ v ≠ 0 := fun eq => hv.1 (by rw [←same,eq,mulVec_zero])
  have lower : ∃ i, ev (phiU sd u) (M *ᵥ simple i) ≤ |ev (phiU sd u) v| := by
    rcases hv.2 A hw with nn|np
    · obtain ⟨i,hi⟩ := one_term nn nz pos
      rw [same] at hi;exact ⟨i,hi.trans (le_abs_self _)⟩
    · have nn : Nonneg (-(A *ᵥ v)) := fun j => neg_nonneg.mpr (np j)
      obtain ⟨i,hi⟩ := one_term nn (neg_ne_zero.mpr nz) pos
      rw [mulVec_neg,same,ev_neg] at hi;exact ⟨i,hi.trans (neg_le_abs _)⟩
  obtain ⟨i,le⟩ := lower
  rw [←ev_phiU,←sq_abs]
  exact (simple_lower hq fr hu cl i (pos i)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pos i).le le _) (residue_pos hq.sk hq.up hq.co hq.wi sd).le)

lemma Solid.floor (hv : Solid Q v) (hq : Base Q) (sd : SpectralData Q) :
    floorH n sd.ρ * sd.ρ ≤ (1+sd.ρ)^2 * |massK sd v| := by
  let a := |ev (pF sd) v|
  let b := |ev (qF sd) v|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have C := residue_pos hq.sk hq.up hq.co hq.wi sd
  have R : 0 < sd.ρ := by linarith [sd.one_lt]
  have F := floor_pos sd
  have approx (t : ℝ) (tpos : 0 < t) : ∃ u, 0 < u ∧ u ≤ t*sd.ρ ∧ t ≤ sd.ρ*u ∧
      floorH n sd.ρ * u ≤ residue sd * (u*b+a)^2 := by
    obtain ⟨u,p,cl,l,h⟩ := near_grid hq sd tpos
    refine ⟨u,p,l,h,(hv.height hq p cl).trans (mul_le_mul_of_nonneg_left ?_ C.le)⟩
    rw [←sq_abs];apply pow_le_pow_left₀ (abs_nonneg _)
    apply (abs_sub _ _).trans;rw [abs_mul,abs_of_pos p]
  have pa : 0 < a := by
    by_contra! no
    have az := ha.antisymm no
    obtain ⟨t,tp,lt⟩ : ∃ t : ℝ, 0 < t ∧ t*sd.ρ * (residue sd * b^2) < floorH n sd.ρ := by
      refine ⟨floorH n sd.ρ / (sd.ρ * (residue sd * b^2) + 1),by positivity,?_⟩
      rw [mul_assoc,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)];linarith
    obtain ⟨u,p,l,_,h⟩ := approx t tp
    rw [←az,add_zero,mul_pow] at h
    have z := (mul_le_mul_of_nonneg_right l (show 0 ≤ residue sd * b^2 by positivity)).trans_lt lt
    linarith only [h,mul_lt_mul_of_pos_right z p]
  have pb : 0 < b := by
    by_contra! no
    have bz := hb.antisymm no
    let t := sd.ρ * (residue sd * a^2 + 1)/floorH n sd.ρ
    obtain ⟨u,p,_,l,h⟩ := approx t (by unfold t;positivity)
    rw [←bz,mul_zero,zero_add] at h
    rw [show t = _ from rfl,div_le_iff₀ F] at l
    linarith only [l,mul_le_mul_of_nonneg_left h R.le,R]
  obtain ⟨u,p,l,h,low⟩ := approx (a/b) (by positivity)
  rw [div_le_iff₀ pb] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ pb] at l
  have bd : (u*b+a)^2 * sd.ρ ≤ (1+sd.ρ)^2 * (a*b)*u := by
    linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h)]
  rw [massK,abs_mul,abs_mul,abs_neg,abs_of_pos C]
  apply (mul_le_mul_iff_left₀ p).mp
  change _ ≤ (1+sd.ρ)^2 * (residue sd * a * b)*u
  linarith only [mul_le_mul_of_nonneg_right low R.le,mul_le_mul_of_nonneg_left bd C.le]
end QuiverMutation.Plane.Free
