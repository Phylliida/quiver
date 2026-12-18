import QuiverMutation.Plane.Free.Trial
/-! ## Scale bounds on *all* admitted spectral trials
Use the univariate algebraic window only for the anchor, r−1 and the
initial projections. No assertion about later heights not vanishing. -/
namespace QuiverMutation.Plane.Free
open Matrix Dyadic Bit Exact Projected
variable {n l a : ℕ} {U : Mat n} {r : ℝ} {p : List ℤ}

lemma Root.range (hr : Root U r) (h : Span l p) (sz : rowS (Dyadic.phiU U) ≤ 2^a) :
    let d := xBits l a
    |LP.eval r p| ≤ (2:ℝ)^(n*d) ∧ (0 < LP.eval r p → 1 ≤ LP.eval r p * 2^(n*d)) := by
  intro d
  let S := rowS (Dyadic.phiU U)
  have hs : (1:ℝ) ≤ S := by exact_mod_cast (show 1 ≤ S by unfold S rowS;omega)
  have sr : |r| ≤ S := by
    have h' := hr.right.le.trans (Rat.cast_le.mpr (cert hr.pass).2.2)
    rw [rhoS,Rat.cast_natCast] at h';rwa [abs_of_pos (by linarith [hr.one_lt] : 0 < r)]
  have norm : norm1 (LP.toPoly p)*(S:ℝ)^(LP.toPoly p).natDegree ≤ (2:ℝ)^d := by
    apply (mul_le_mul (norm1_toPoly_le p) (pow_le_pow_right₀ hs (natDegree_toPoly_le p))
      (by positivity) (by exact_mod_cast Exact.lnorm_nonneg p)).trans
    have u : ((lnorm p).toNat:ℝ) = (lnorm p:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (Exact.lnorm_nonneg p)
    rw [←u];exact_mod_cast x_bound h sz
  obtain ⟨v,hv,e⟩ := hr.eig
  have g := algebraic_window _ hv e hs (fun i => (rowsum_le_rowS _ i).trans (sub_le_self _ (by norm_num))) norm sr
  rw [← LP.eval_eq] at g
  have le : 1 ≤ ((2:ℝ)^d)^(n-1) := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have lo : ((2:ℝ)^d)^(n-1) ≤ 2^(n*d) := by
    rw [mul_comm n,pow_mul];exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)
  rcases g with z|⟨b,c⟩
  · rw [abs_eq_zero] at z;rw [z,abs_zero];exact ⟨by positivity,by simp⟩
  refine ⟨c.trans (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ le)),fun pos => ?_⟩
  rw [abs_of_pos pos,inv_le_iff_one_le_mul₀ (by positivity)] at b
  exact b.trans (mul_le_mul_of_nonneg_left lo pos.le)

/-- A common exponent for the height and the possible negative product. -/
def sky (n d : ℕ) := d*(3*n+10)

lemma scale_bound {d : ℕ} {q : ℝ} (hr : 1 < r) (hq : 0 < q)
    (rhi : 1+r ≤ (2:ℝ)^d) (rlo : 1 ≤ (r-1)*2^d) (qhi : q ≤ (2:ℝ)^d) (qlo : 1 ≤ q*2^d) :
    let δ := scale r (mu n r q)
    (2:ℝ)^d ≤ 2^(sky n d)*δ ∧ q*(1+r)^(n-1) ≤ (2^(sky n d)*δ)^2 := by
  intro δ
  let H := (2:ℝ)^d
  have one : 1 ≤ H := one_le_pow₀ (by norm_num)
  have pp : 0 < H := by positivity
  have rp : 0 < r := by linarith
  have a : 0 < r-1 := by linarith
  have e : 1 ≤ Real.sqrt q * H := by
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    rw [one_pow,mul_pow,Real.sq_sqrt hq.le];exact qlo.trans (mul_le_mul_of_nonneg_left (by nlinarith : H ≤ H^2) hq.le)
  have b : 1 ≤ δ * H^(2*n+6) := by
    have t := one_le_mul_of_one_le_of_one_le (one_le_pow₀ rlo (n:=2)) e
    have k : r*(1+r)^(2*n+2) ≤ H^(2*n+3) := by
      rw [pow_succ' H];exact mul_le_mul (by linarith : r ≤ H) (pow_le_pow_left₀ (by positivity) rhi _) (by positivity) pp.le
    change 1 ≤ ((r-1) * ((r-1)/(1+r)^(2*n+2) * Real.sqrt q)/r) * H^(2*n+6)
    rw [div_mul_eq_mul_div,le_div_iff₀ rp,one_mul,div_mul_eq_mul_div,←mul_div_assoc,
      div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    apply k.trans
    have j := mul_le_mul_of_nonneg_left t (pow_pos pp (2*n+3)).le
    rw [show 2*n+6 = (2*n+3)+3 by omega,pow_add H (2*n+3) 3]
    unfold H at *;linarith only [j]
  have high : H^(n+4) ≤ 2^(sky n d) * δ := by
    rw [sky,pow_mul,show 3*n+10 = (n+4)+(2*n+6) by omega,pow_add ((2:ℝ)^d) (n+4) (2*n+6),mul_assoc,mul_comm _ δ]
    exact le_mul_of_one_le_right (by positivity) b
  refine ⟨(le_self_pow₀ one (by omega : n+4 ≠ 0)).trans high,?_⟩
  have sm : q*(1+r)^(n-1) ≤ H^(n+4) := by
    apply (mul_le_mul qhi (pow_le_pow_left₀ (by positivity) rhi _) (by positivity) pp.le).trans
    rw [←pow_succ'];exact pow_le_pow_right₀ one (by omega)
  exact (sm.trans high).trans (le_self_pow₀ ((one_le_pow₀ one).trans high) (by decide))

/-- Width for the initial data. -/
def entryExp (n s : ℕ) := n * xBits (n*n+normExp n s+2) (SelC.aS n s)+1

theorem initial_scale {m : Meter} (B : Mat n) (o : Equiv.Perm (Fin n)) {j : Fin n}
    (z : Start (companionAt B o) j m) (hr : Root (companionAt B o) r) :
    let q := LP.eval r z.d.q
    let k := sky n (entryExp n (maxAbs B).size)
    let δ := scale r (mu n r q)
    (∀ i, heights (z.d.row r) (start z.device.sg) i ≤ 2^k * δ) ∧ q*(1+r)^(n-1) ≤ (2^k * δ)^2 := by
  intro q k δ
  let l := n*n+normExp n (maxAbs B).size
  let t := n*xBits (l+2) (SelC.aS n (maxAbs B).size)
  have mag (p : List ℤ) (h : Span (l+2) p) : |LP.eval r p| ≤ 2^t ∧
      (0 < LP.eval r p → 1 ≤ LP.eval r p * 2^t) := hr.range h (radius B o)
  have r1 := hr.one_lt
  have lo := mag [-1,1] ((show Span 2 _ from ⟨by decide,by decide⟩).mono (by omega))
  have hi := mag [1,1] ((show Span 2 _ from ⟨by decide,by decide⟩).mono (by omega))
  rw [show LP.eval r [-1,1] = r-1 by simp [LP.eval];ring] at lo
  rw [show LP.eval r ([1,1]:List ℤ) = 1+r by simp [LP.eval],abs_of_pos (by linarith : 0 < 1+r)] at hi
  have sm : Small z.d l := by rw [z.frm];exact small_actual B o j
  have q0 : 0 < q := z.nz hr
  have jq := mag z.d.q (sm.q.mono (by omega))
  have bump : (2:ℝ)^t ≤ 2^(t+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨hu,hv⟩ := scale_bound (n:=n) r1 q0 (hi.1.trans bump)
    ((lo.2 (by linarith)).trans (mul_le_mul_of_nonneg_left bump (by linarith)))
    (((le_abs_self q).trans jq.1).trans bump) ((jq.2 q0).trans (mul_le_mul_of_nonneg_left bump q0.le))
  refine ⟨fun i => le_trans ?_ hu,hv⟩
  have a := abs_le.mp (mag _ ((sm.A i).mono (by omega))).1
  have f := abs_le.mp (mag _ ((sm.F i).mono (by omega))).1
  simp only [heights,start,orient,ev_smul,ev_simple,Forms.row,pow_succ]
  split <;> push_cast <;> linarith only [a,f]
end QuiverMutation.Plane.Free
