import QuiverMutation.TwoPages.Section
import QuiverMutation.Plane.Poly

/-! A successful trial has a strict chart and uniform height bounds on
*every* reachable basis. These, not the cost of a search for a chamber,
supply the number of epochs. -/
namespace QuiverMutation.TwoPages
open Plane Matrix
variable {n : ℕ} {Q U L B : Mat n} {sd : SpectralData Q} {a : Fin n} {β : ℕ}
    {φ : Fin n → ℝ} {o : Equiv.Perm (Fin n)}

/-- This is a static certificate; no execution-dependent assumptions. -/
structure Good (U : Mat n) (φ : Fin n → ℝ) (β : ℕ) where
  C : Chart U φ
  small : C.Small (box n β)
  strict : Strict C (H0 n β)
  rank : 2 ≤ n

lemma H_le (hn : 2 ≤ n) (β : ℕ) :
    (H0 n β : ℝ)^(2*n) * (H0 n β : ℝ)^2 ≤ (M0 n β:ℝ) := by
  have h : 1 ≤ D0 n β := by have := (d_large (β := β) (by omega : 0 < n)).1;omega
  have hh : (1:ℝ) ≤ (H0 n β:ℝ) := by exact_mod_cast (show 1 ≤ H0 n β from Nat.one_le_pow _ _ h)
  rw [←pow_add, M0, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  exact le_trans (pow_le_pow_right₀ hh (by omega : 2*n+2 ≤ 3*n))
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))

lemma M0_le (hn : 2 ≤ n) (β : ℕ) : M0 n β ≤ 2^boxExp n β.size := by
  have p : 0 < D0 n β := by have := (d_large (β := β) (by omega : 0 < n)).1;omega
  have e : 0 < M1 n β := by unfold M1 M0 H0;positivity
  apply le_trans _ (box_le n β)
  change M0 n β ≤ D0 n β * (1+β)^(n-1) * M1 n β^2
  exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 1+n*D0 n β)).trans
    ((show M1 n β ≤ M1 n β^2 from Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_left _ (by positivity)))

theorem good_trial (hq : Base Q) (sd : SpectralData Q) (tr : IsTransport Q (companionAt B o) L)
    (a : Fin n) : ∃ j : Fin (n+1), Nonempty (Good (companionAt B o)
      (line (companionAt B o) a sd.ρ (point sd.ρ j)) (maxAbs B)) := by
  have ht : IsUnitri (companionAt B o) := companion_isUnitri _
  obtain ⟨F⟩ := family hq sd tr ht a
  obtain ⟨j,k,cuts⟩ := shared_cut hq sd F.hu
  have pos : 0 < radius n sd.ρ := div_pos (step_pos sd.one_lt _) (by norm_num)
  have hp : 0 < point sd.ρ j := by linarith [(inside sd.one_lt j).1]
  let A := F.axis ht hp
  have base : Cut sd A.u (fun _ => False) k := cuts _ (by linarith) (by linarith)
  obtain ⟨w,hw⟩ := secFrame_exists hq.sk hq.up (cut_section hq base)
  obtain ⟨S⟩ := make_slice hq A base hw
  obtain ⟨M,bound⟩ := base_bounds hq A
  let D := D0 n (maxAbs B)
  have hn := pos_of_spectralData sd
  have one : 1 ≤ (D:ℤ) := by exact_mod_cast (show 1 ≤ D by exact_mod_cast M.one)
  have bu : Entry (companionAt B o) D := by
    intro i j
    exact_mod_cast companion_max (Q := relabel o B) one (fun x y =>
      (abs_le_maxAbs B (o x) (o y)).trans (Int.ofNat_le.mpr (by unfold D;have := (d_large (β := maxAbs B) hn).2;omega))) i j
  have hq' (i j) : |S.chart.Q i j| ≤ (D:ℤ) := by
    rw [S.rel,relabel_apply];unfold secQ;split_ifs <;> simpa using bound (S.τ i) (S.τ j)
  have be : Entry (companion S.chart.Q) D := by
    intro i j;exact_mod_cast companion_max one hq' i j
  have st : Strict S.chart (H0 n (maxAbs B)) := by
    rw [H0,Nat.cast_pow]
    exact strict_slice hq F ht j cuts hp hw S (range_of_control hn M sd.one_lt)
      (envelope M be (companion_isUnitri _) hn) (envelope M bu ht hn)
  refine ⟨j,⟨⟨S.chart,chart_small S.chart one hq' ?_,st,two_le hq⟩⟩⟩
  intro i
  have h := st.mass (simple i) (S.chart.input i)
  rw [←col_eq_mulVec_simple,ev_simple] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right (st.upper i) (by positivity))
  rw [mul_comm ((H0 n (maxAbs B):ℝ)^2)] at h'
  have e := h'.trans (H_le (two_le hq) (maxAbs B))
  have le : M0 n (maxAbs B) ≤ M1 n (maxAbs B) := Nat.le_mul_of_pos_left _ (by omega : 0 < 1+n*D)
  exact_mod_cast e.trans (Nat.cast_le.mpr le)

lemma Good.atlas (g : Good U φ β) : Atlas U φ (box n β) := by
  intro Z _ hz
  refine ⟨g.C,g.small,fun v h r => ?_⟩
  have := g.strict.lower r
  rw [hz v h,abs_zero,zero_mul] at this
  linarith

lemma Good.window (g : Good U φ β) {sg : Query n} {b : Basis n} (ex : ExactHeight sg φ)
    (hr : Plane.Reach U φ sg b) (i : Fin n) :
    Window (((H0 n β:ℝ)^(2*n))⁻¹) (boxExp n β.size) (heights φ b i) := by
  have p : 0 < (H0 n β:ℝ) := lt_of_lt_of_le zero_lt_one g.strict.one
  have h : heights φ b i ≤ |φ i| := by
    induction hr with
    | init =>
      unfold heights start orient
      simp only [ev_smul,ev_simple]
      split <;> push_cast
      · simpa using neg_le_abs (φ i)
      · simpa using le_abs_self (φ i)
    | next _ _ _ _ _ d ih => exact (d.le i).trans ih
  right
  have l : 1 ≤ |heights φ b i| * (H0 n β:ℝ)^(2*n) := g.strict.lower (g.C.roots hr i)
  rw [abs_of_nonneg (hr.nn ex i)] at l
  constructor
  · exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr l
  · rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left (h.trans (g.strict.upper i)) (by positivity))
      ((H_le g.rank β).trans ?_)
    exact_mod_cast M0_le g.rank β
end QuiverMutation.TwoPages
