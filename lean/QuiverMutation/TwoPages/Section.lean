import QuiverMutation.TwoPages.Pencil
import QuiverMutation.TwoPages.Separation

namespace QuiverMutation.TwoPages
open Plane Matrix ST
variable {n : ℕ} {Q U B : Mat n} {sd : SpectralData Q} {a : Fin n} {H : ℝ}
    {φ : Fin n → ℝ} {o : Equiv.Perm (Fin n)}

/-- Pairing an affine function against an integral vector of one sign. -/
lemma lower_sum {v : Vec n} {f : Fin n → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (one : ∀ i, 1 ≤ f i * d) (hv : Nonneg v ∨ ∀ i, v i ≤ 0) :
    ∑ i, |(v i : ℝ)| ≤ |ev f v| * d := by
  have pos (i) : 0 ≤ f i := le_of_not_gt fun neg =>
    not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg neg.le hd) (zero_lt_one.trans_le (one i))
  have eq : (∑ i, |(v i:ℝ)| * f i) = |ev f v| := by
    rw [ev_eq_sum_simple]
    rcases hv with h|h
    · rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast h i) (pos i))]
      exact Finset.sum_congr rfl fun i _ => by rw [abs_of_nonneg (show (0:ℝ) ≤ v i by exact_mod_cast h i)]
    · rw [abs_of_nonpos (Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h i) (pos i)),←Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [abs_of_nonpos (show (v i:ℝ) ≤ 0 by exact_mod_cast h i),neg_mul]
  rw [←eq,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by rw [mul_assoc]; exact le_mul_of_one_le_right (abs_nonneg _) (one i)

structure Strict (C : Chart U φ) (H : ℝ) : Prop where
  one : 1 ≤ H
  upper : ∀ i, |φ i| ≤ H^2
  mass : ∀ v, IsRealRoot (cartan C.Q) (C.L *ᵥ v) →
    ∑ i, |((C.L *ᵥ v) i:ℝ)| ≤ |ev φ v| * H^(2*n)

lemma Strict.lower {C : Chart U φ} (st : Strict C H) {v : Vec n}
    (r : IsRealRoot (cartan C.Q) (C.L *ᵥ v)) : 1 ≤ |ev φ v| * H^(2*n) := by
  have hn := realRoot_ne_zero C.skew r
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  exact le_trans (b := |((C.L *ᵥ v) i:ℝ)|)
    (by exact_mod_cast (show (1:ℤ) ≤ |(C.L *ᵥ v) i| by change (C.L *ᵥ v) i ≠ 0 at hi;rcases lt_or_gt_of_ne hi with e|e <;> [rw [abs_of_neg e];rw [abs_of_pos e]] <;> omega))
    ((Finset.single_le_sum (f := fun j => |((C.L *ᵥ v) j:ℝ)|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans (st.mass v r))

lemma two_le (hq : Base Q) : 2 ≤ n := by
  obtain ⟨z,hz⟩ := wild_deg3 hq.sk hq.up hq.wi
  by_contra! small
  have eq (x : Fin n) : x = z := Fin.ext (by omega)
  have e : Q z z = 0 := by have := hq.sk z z;omega
  have : ∑ x, |Q z x| = 0 := Finset.sum_eq_zero fun x _ => by rw [eq x,e,abs_zero]
  omega

theorem strict_slice (hq : Base Q) (F : Family U a sd) (ht : IsUnitri U)
    (j : Fin (n+1)) {k : Fin n → ℤ} {w : Mat n}
    (cuts : ∀ t : ℝ, point sd.ρ j - radius n sd.ρ ≤ t → t ≤ point sd.ρ j + radius n sd.ρ →
      Cut sd (F.u*t) (fun _ => False) k)
    (hp : 0 < point sd.ρ j) (hw : SecFrame Q k w) (S : Slice (F.axis ht hp) k w)
    (hH : Range n sd.ρ H) (hK : Envelope n H (kernelAt (companion S.chart.Q) sd.ρ))
    (hV : Envelope n H (kernelAt U sd.ρ)) : Strict S.chart H := by
  let t := point sd.ρ j
  let d := radius n sd.ρ
  have hn := pos_of_spectralData sd
  have hd : 0 < d := div_pos (step_pos sd.one_lt n) (by norm_num)
  obtain ⟨lt,gt⟩ : 1 < t-d ∧ t+d < sd.ρ^2 := inside sd.one_lt j
  have tu : 1+t ≤ H := by linarith [hH.upper]
  have pH := hH.one
  have pH' : 0 < H := by linarith
  have cut := cuts t (by linarith) (by linarith)
  have ek := S.kernel hq (cut_section hq cut) hw
  have rays := section_rays hq (mul_pos F.hu hp) cut hw S.τ
  let P := project (pF sd) w S.τ
  let R := project (qF sd) w S.τ
  let f := fun i => F.c * (F.u*t*R i - P i)
  have h1 (i) : 1 ≤ f i * H^(2*n) := by
    let x := -F.c * P i
    let y := F.c * F.u * R i
    have val (s) (l : t-d ≤ s) (u : s ≤ t+d) : 0 ≤ x+s*y := by
      have h : w *ᵥ simple (S.τ i) ∈ WPos Q w :=
        ⟨simple _,⟨.simple _,fun k => by simp [simple,Pi.single_apply];split <;> norm_num⟩,rfl⟩
      have q := cut_pos hq (mul_pos F.hu (by linarith : 0 < s)) (cuts s l u) hw h
      rw [ev_phiU] at q
      convert mul_nonneg F.hc.le q using 1;unfold x y P R project;ring
    have hres := residue_pos hq.sk hq.up hq.co hq.wi sd
    have d1 : kernelAt U sd.ρ a a ≠ 0 := by
      rw [kernel_transport hq.sk hq.up hq.co hq.wi sd F.gram ht]
      obtain ⟨p,q⟩ := pq_ne_zero hq.sk hq.up hq.co hq.wi sd (F.roots a)
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hres.ne') p) q
    have d2 : kernelAt (companion S.chart.Q) sd.ρ i i ≠ 0 := by
      rw [ek];exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hres.ne') (rays.nz i).1) (rays.nz i).2
    have prod : 1 ≤ |x*y| * (H^(n-1))^2 := by
      have e : x*y = |kernelAt U sd.ρ a a| * kernelAt (companion S.chart.Q) sd.ρ i i := by
        rw [ek];change _ = _ * (-residue sd * P i * R i)
        unfold x y;linear_combination -P i * R i * F.norm
      rw [e,abs_mul,abs_abs,sq,mul_mul_mul_comm]
      exact one_le_mul_of_one_le_of_one_le (hV.lower a a d1) (hK.lower i i d2)
    rw [show f i = x+t*y by unfold f x y;ring]
    exact mixed_floor hn pH hp.le tu hH.lower prod (val _ le_rfl (by linarith)) (val _ (by linarith) le_rfl)
  refine ⟨pH,?_,?_⟩
  · intro i
    let s := if SignType.sign (kernelAt U sd.ρ a a) = -1 then (-1:ℝ) else 1
    have es : |s| = 1 := by unfold s;split <;> norm_num
    unfold line;dsimp only
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,es,one_mul,abs_of_pos hp]
    calc _ ≤ H + t*H := add_le_add (hV.upper _ _) (mul_le_mul_of_nonneg_left (hV.upper _ _) hp.le)
         _ = (1+t)*H := by ring
         _ ≤ H^2 := by rw [sq];gcongr
  · intro v hv
    have eq : ev f (S.chart.L *ᵥ v) = ev (line U a sd.ρ t) v := by
      rw [F.row t,ev_phiU,←show ev P (S.chart.L *ᵥ v) = ev (pF sd) (F.L *ᵥ v) from S.evaluate _ _,
        ←show ev R (S.chart.L *ᵥ v) = ev (qF sd) (F.L *ᵥ v) from S.evaluate _ _]
      simp only [ev,f,Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl;intro i _;ring
    rw [←eq]
    exact lower_sum (by positivity) h1 (ST.realRoot_nonneg_or_nonpos S.chart.skew hv)

end QuiverMutation.TwoPages
