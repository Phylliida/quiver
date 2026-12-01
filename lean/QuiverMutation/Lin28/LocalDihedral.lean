import QuiverMutation.Lin28.LocalHeights
import QuiverMutation.AccelRoots

/-!
# Log 28, local layer: the dihedral inputs (I1) dominance and (I3) the imaginary direction

In the Accel setting (`B` skew, `φ` generic with a target chamber `w₀`: `PosSys B φ = WPos B w₀`). Both proofs use
the chains through a positive pair (`Accel.chain`, `Accel.chain_not_allpos`: the two chains through `x, y` cannot
both stay in `P`, which replaces Dyer's canonical simple systems).

* `dominance_height` (**I1**, V12 §6.18 in heights): for `x, y ∈ P`, `x ≠ y`, `α = ⟨y,x⟩ ≥ 2`, `h(x) < h(y)`:
  `μ_α h(x) ≤ h(y)`. If `μ_α h(x) > h(y)`, the heights `c_k` of the chain `y, x, αx − y, …` satisfy
  `c_{k+1} > μ⁻¹ c_k > 0` for all `k`, so that chain stays in `P`, as does the other one.
* `imaginary_direction` (**I3**, log 28 §5.2): if moreover the PE bound `⟨ρ, z⟩ h(ρ) < H` holds for every
  `ρ ∈ P` (input **I2** for `z = z_K`), then `⟨v, z⟩ − μ_α ⟨u, z⟩ ≤ 0` for `u, v ∈ P`, `h(u) < h(v)`,
  `α = ⟨v,u⟩ ≥ 2`. The chain `v, u, αu − v, …` leaves `P` and then stays in `−P` with heights `≤ c_{k₀} < 0`;
  its terms are `useq(k+1) u − useq k v` with `useq(k+1)/useq k → μ_α`, and `limit_pairing_nonpos` concludes.
-/

namespace QuiverMutation.Lin28

open Matrix Filter Topology Accel

variable {n : ℕ}

/-! ### The integer sequence `useq` -/

lemma useq_ge {α : ℤ} (hα : 2 ≤ α) : ∀ k : ℕ, (k : ℤ) ≤ useq α k ∧ useq α k + 1 ≤ useq α (k + 1) := by
  intro k
  induction k with
  | zero => simp [useq]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by push_cast; omega, ?_⟩
    show useq α (k + 1) + 1 ≤ α * useq α (k + 1) - useq α k
    nlinarith

lemma muP_pos {α : ℝ} (hα : 2 ≤ α) : 0 < muP α := by
  unfold muP; have := Real.sqrt_nonneg (α ^ 2 - 4); linarith

/-- `useq(k+1) − μ useq k = μ^{-k}`. -/
lemma useq_err {α : ℤ} (hα : 2 ≤ α) : ∀ k, (useq α (k + 1) : ℝ) - muP α * useq α k = (muP α)⁻¹ ^ k := by
  have hαR : (2 : ℝ) ≤ α := by exact_mod_cast hα
  have hm := muP_mul hαR
  have hμ := muP_pos hαR
  intro k
  induction k with
  | zero => simp [useq]
  | succ k ih =>
    have hrec : (useq α (k + 2) : ℝ) = α * useq α (k + 1) - useq α k := by
      show ((α * useq α (k + 1) - useq α k : ℤ) : ℝ) = _; push_cast; ring
    have hinv : (α : ℝ) - muP α = (muP α)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hm)
    rw [hrec, pow_succ, ← ih, ← hinv]
    linear_combination (useq α k : ℝ) * hm

lemma useq_ratio {α : ℤ} (hα : 2 ≤ α) :
    Tendsto (fun k => (useq α (k + 1) : ℝ) / useq α k) atTop (𝓝 (muP α)) := by
  have hαR : (2 : ℝ) ≤ α := by exact_mod_cast hα
  have hμ := muP_pos hαR
  have hμ1 : 1 ≤ muP α := by
    unfold muP; have := Real.sqrt_nonneg ((α : ℝ) ^ 2 - 4); linarith
  have hge := useq_ge hα
  -- `|ratio − μ| ≤ 1/useq k → 0`
  have hlim : Tendsto (fun k : ℕ => (1 : ℝ) / useq α k) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    exact_mod_cast (hge k).1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hpos : (0 : ℝ) < useq α k := by
    have := (hge k).1; have : (1 : ℤ) ≤ useq α k := by omega
    exact_mod_cast (show (0 : ℤ) < useq α k by omega)
  have e : (useq α (k + 1) : ℝ) / useq α k - muP α = (muP α)⁻¹ ^ k / useq α k := by
    rw [← useq_err hα k]; field_simp
  rw [Real.norm_eq_abs, e, abs_div, abs_of_pos hpos, abs_of_pos (by positivity)]
  apply div_le_div_of_nonneg_right _ hpos.le
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hμ1)

lemma chain_eq_useq (α : ℤ) (y x : Vec n) :
    ∀ k, chain α y x (k + 1) = useq α (k + 1) • x - useq α k • y ∧
      chain α y x (k + 2) = useq α (k + 2) • x - useq α (k + 1) • y := by
  intro k
  induction k with
  | zero =>
    refine ⟨by ext i; simp [chain, useq], ?_⟩
    ext i; simp [chain, useq]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    show α • chain α y x (k + 2) - chain α y x (k + 1) = _
    rw [ih.1, ih.2]
    ext i; simp [useq]; ring

section Chamber

variable {B : Mat n} (hB : IsSkew B) {φ : Fin n → ℝ} {w0 : Mat n} (hw0 : IsW (cartan B) w0)
  (hP : PosSys B φ = WPos B w0)

include hB hw0 hP in
/-- **(I1) Dominance in heights** (V12 §6.18): `μ_α h(x) ≤ h(y)`. -/
theorem dominance_height {x y : Vec n} (hx : x ∈ PosSys B φ) (hy : y ∈ PosSys B φ) (hne : x ≠ y)
    (hα : 2 ≤ bil (cartan B) y x) (hxy : ev φ x < ev φ y) :
    muP (bil (cartan B) y x) * ev φ x ≤ ev φ y := by
  by_contra hcon
  push Not at hcon
  set α := bil (cartan B) y x
  have hαR : (2 : ℝ) ≤ α := by exact_mod_cast hα
  have hm := muP_mul hαR
  have hμ := muP_pos hαR
  set μ := muP α
  have hroots := chain_props hB hx.1 hy.1
  set c : ℕ → ℝ := fun k => ev φ (chain α y x k)
  have hc : ∀ k, 0 < c (k + 1) ∧ c k < μ * c (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨hx.2, by simpa [c, chain] using hcon⟩
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      have hrec : c (k + 2) = α * c (k + 1) - c k := chain_ev φ α y x k
      have hlow : (α - μ) * c (k + 1) < c (k + 2) := by rw [hrec]; nlinarith
      have hαμ : 0 < α - μ := by nlinarith
      refine ⟨by nlinarith, ?_⟩
      show c (k + 1) < μ * c (k + 2)
      nlinarith
  have hf : ∀ k, chain α y x k ∈ PosSys B φ := by
    intro k
    cases k with
    | zero => exact hy
    | succ k => exact ⟨(hroots (k + 1)).1, (hc k).1⟩
  exact chain_not_allpos hB hw0 hP hx hy hne hα hf (pos_of_le hB hx hy hα hxy.le)

include hB hw0 hP in
/-- **(I3) The imaginary direction** (log 28 §5.2): with the PE bound for `z` (input I2), `⟨v − μ_α u, z⟩ ≤ 0`. -/
theorem imaginary_direction (hgen : Generic B φ) {u v : Vec n} (hu : u ∈ PosSys B φ) (hv : v ∈ PosSys B φ)
    (hne : u ≠ v) (hα : 2 ≤ bil (cartan B) v u) (huv : ev φ u < ev φ v) {z : Vec n} {H : ℝ}
    (hPE : ∀ ρ ∈ PosSys B φ, (bil (cartan B) ρ z : ℝ) * ev φ ρ < H) :
    (bil (cartan B) v z : ℝ) - muP (bil (cartan B) v u) * bil (cartan B) u z ≤ 0 := by
  set α := bil (cartan B) v u
  have hS := isCartanLike_cartan hB
  have hroots := chain_props hB hu.1 hv.1
  -- the chain `v, u, αu − v, …` leaves `P`
  have hout : ∃ k, chain α v u k ∉ PosSys B φ := by
    by_contra h; push Not at h
    exact chain_not_allpos hB hw0 hP hu hv hne hα h (pos_of_le hB hu hv hα huv.le)
  classical
  set k0 := Nat.find hout
  have hk0 : chain α v u k0 ∉ PosSys B φ := Nat.find_spec hout
  have hbefore : ∀ k < k0, chain α v u k ∈ PosSys B φ := fun k hk => by
    by_contra h; exact Nat.find_min hout hk h
  have hk0ge : 2 ≤ k0 := by
    by_contra h; push Not at h
    interval_cases hk : k0
    · exact hk0 hv
    · exact hk0 hu
  obtain ⟨j, hj⟩ : ∃ j, k0 = j + 2 := ⟨k0 - 2, by omega⟩
  set c : ℕ → ℝ := fun k => ev φ (chain α v u k)
  have hrec : ∀ k, c (k + 2) = α * c (k + 1) - c k := fun k => chain_ev φ α v u k
  have hαR : (2 : ℝ) ≤ α := by exact_mod_cast hα
  have hck0 : c k0 < 0 := by
    have hroot : IsRealRoot (cartan B) (chain α v u k0) := by
      rw [hj]; exact (hroots (j + 1)).2.1
    have hne0 := hgen _ hroot
    rcases lt_or_gt_of_ne hne0 with h | h
    · exact h
    · exact absurd ⟨hroot, h⟩ hk0
  have hprev : 0 < c (j + 1) := (hbefore (j + 1) (by omega)).2
  -- after leaving `P`, heights decrease
  have hck0' : c (j + 2) < 0 := by rw [← hj]; exact hck0
  have hdec : ∀ m, c (k0 + m + 1) < c (k0 + m) ∧ c (k0 + m) ≤ c k0 := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, le_rfl⟩
      show c (k0 + 1) < c k0
      rw [hj]
      have := hrec (j + 1)
      show c (j + 1 + 2) < c (j + 2)
      rw [this]
      show (α : ℝ) * c (j + 2) - c (j + 1) < c (j + 2)
      nlinarith
    | succ m ih =>
      obtain ⟨h1, h2⟩ := ih
      have hr := hrec (k0 + m)
      show c (k0 + m + 2) < c (k0 + m + 1) ∧ c (k0 + m + 1) ≤ c k0
      have hneg : c (k0 + m + 1) < 0 := by linarith
      refine ⟨?_, by linarith⟩
      rw [hr]
      nlinarith
  -- the positive roots `ρ_m = −chain (k0 + m)`
  have hvec := chain_eq_useq α v u
  set ρ : ℕ → Vec n := fun m => -chain α v u (k0 + m)
  have hρP : ∀ m, ρ m ∈ PosSys B φ := by
    intro m
    have hroot : IsRealRoot (cartan B) (chain α v u (k0 + m)) := by
      rw [show k0 + m = (j + m + 1) + 1 by omega]; exact (hroots (j + m + 1)).2.1
    refine ⟨hroot.neg hS, ?_⟩
    simp only [ρ, ev_neg]
    have := (hdec m).2
    linarith
  have hρh : ∀ m, -c k0 ≤ ev φ (ρ m) := fun m => by
    simp only [ρ, ev_neg]; have := (hdec m).2; linarith
  have hρeq : ∀ m, ρ m = useq α (k0 + m - 1) • v - useq α (k0 + m) • u := by
    intro m
    have h := (hvec (k0 + m - 1)).1
    rw [show k0 + m - 1 + 1 = k0 + m by omega] at h
    simp only [ρ, h, neg_sub]
  -- the limit
  set f : ℕ → ℝ := fun m => (bil (cartan B) (ρ m) z : ℝ)
  set Bm : ℕ → ℝ := fun m => (useq α (k0 + m - 1) : ℝ)
  have hf : ∀ m, f m = Bm m * bil (cartan B) v z - (useq α (k0 + m) : ℝ) * bil (cartan B) u z := by
    intro m
    simp only [f, Bm, hρeq m, bil, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    push_cast; ring
  have hge := useq_ge hα
  have hBpos : ∀ m, 0 < Bm m := fun m => by
    have := (hge (k0 + m - 1)).1
    show (0 : ℝ) < (useq α (k0 + m - 1) : ℝ)
    exact_mod_cast (show (0 : ℤ) < useq α (k0 + m - 1) by omega)
  have hBtend : Tendsto Bm atTop atTop := by
    refine tendsto_atTop_mono (fun m => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
    have := (hge (k0 + m - 1)).1
    have : (m : ℤ) ≤ useq α (k0 + m - 1) := by omega
    show (m : ℝ) ≤ (useq α (k0 + m - 1) : ℝ)
    exact_mod_cast this
  have hratio : Tendsto (fun m => (useq α (k0 + m) : ℝ) / Bm m) atTop (𝓝 (muP α)) := by
    have h := (useq_ratio hα).comp (tendsto_atTop_atTop_of_monotone (f := fun m => k0 + m - 1)
      (fun a b hab => by show k0 + a - 1 ≤ k0 + b - 1; omega)
      (fun b => ⟨b + 1, by show b ≤ k0 + (b + 1) - 1; omega⟩))
    refine h.congr (fun m => ?_)
    simp only [Function.comp, Bm]
    rw [show k0 + m - 1 + 1 = k0 + m by omega]
  have hlim : Tendsto (fun m => f m / Bm m) atTop
      (𝓝 ((bil (cartan B) v z : ℝ) - muP α * bil (cartan B) u z)) := by
    have : (fun m => f m / Bm m) =
        fun m => (bil (cartan B) v z : ℝ) - (useq α (k0 + m) : ℝ) / Bm m * bil (cartan B) u z := by
      funext m; rw [hf m]; field_simp [(hBpos m).ne']
    rw [this]
    exact tendsto_const_nhds.sub (hratio.mul tendsto_const_nhds)
  have hc0 : 0 < -c k0 := by linarith
  exact limit_pairing_nonpos hc0 hρh (fun m => hPE (ρ m) (hρP m)) hBtend hlim

end Chamber

end QuiverMutation.Lin28
