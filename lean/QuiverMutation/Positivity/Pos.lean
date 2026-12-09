import QuiverMutation.Positivity.R2

/-!
# Positivity of the walls of the cluster scattering diagram (GHKK Thm 1.13, skew-symmetric case)

`qpos_all : ∀ d, QPos d` by induction (`qpos_zero`, `qpos_step`, `r2Pos_of_two`, `r2two_of`).

* `gcsd_wall_pos`: for every skew `B`, positive data on the coordinate rays (`Σ_t (c_t/t) Li_{t e_a}`, `c_t ∈ ℕ`),
  primitive `v` and generic `z ∈ v^⊥`, the wall element `g_0^z` equals `∏_t Ψ[t v]^{c'_t/t}` with `c'_t ∈ ℕ` modulo
  every degree.
* `csd_wall_pos`: the same for the consistent scattering element `csd hB` (data `Li_{e_a}`), i.e. GHKK, *Canonical
  bases for cluster algebras*, JAMS 31 (2018), Thm 1.13 (positivity of the wall functions), skew-symmetric case.
* `posU_one`: the wall function of `posU v c N` is `U_m = exp(Σ_t c_t ⟨m,v⟩ log(1 + y^{t v})) = ∏_t (1+y^{tv})^{c_t⟨m,v⟩}`.
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

/-- **`Q(d)` for all `d`.** -/
theorem qpos_all : ∀ d, QPos d
  | 0 => qpos_zero
  | d + 1 => by
    have h : QPos (d + 1 - 1) := by rw [show d + 1 - 1 = d by omega]; exact qpos_all d
    exact qpos_step (Nat.succ_pos d) h (r2Pos_of_two (r2two_of (Nat.succ_pos d) h))

/-- **Wall positivity for generalized CSDs.** -/
theorem gcsd_wall_pos {n : ℕ} {B : Mat n} (hB : IsSkew B) (c : Fin n → ℕ → ℕ) (N : ℕ) {v : Fin n →₀ ℕ}
    (hv : IsPrim v) {z : Fin n → ℝ} (hz : GenZ z v) (hzv : zval z v = 0) (d : ℕ) :
    PosMod hB d v (zeroPart B (Sall n) AddClosed.sall z (gcsd hB c N)) :=
  qpos_all d n B hB c N v hv z hz hzv

lemma csd_eq_gcsd {n : ℕ} {B : Mat n} (hB : IsSkew B) : csd hB = gcsd hB (fun _ => delta1) 1 := by
  refine thetaD_injective AddClosed.sall zero_not_mem_sall hB (csd_mem hB) (gcsd_mem hB _ 1) ?_
  rw [csd_thetaD, gcsd_thetaD, csdTheta, posTheta]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [posRay_delta1, liH_eb]

/-- **GHKK, JAMS 2018, Thm 1.13 (skew-symmetric case)**: every wall of the cluster scattering diagram is
positive. For `B` skew-symmetric, `v` primitive and `z` generic on `v^⊥` (`z` vanishes on `ℤⁿ` exactly along
`ℚ v`), the wall element `Wz hB z = (csd hB)_0^z` is, modulo every degree `d`, of the form
`posU v c N = ∏_t Ψ[t v]^{c_t / t}` with `c_t ∈ ℕ`, i.e. its wall function is `∏_t (1 + y^{t v})^{c_t}`
(see `posU_one`). -/
theorem csd_wall_pos {n : ℕ} {B : Mat n} (hB : IsSkew B) {v : Fin n →₀ ℕ} (hv : IsPrim v) {z : Fin n → ℝ}
    (hz : GenZ z v) (hzv : zval z v = 0) (d : ℕ) : PosMod hB d v (Wz hB z) := by
  rw [Wz, csd_eq_gcsd hB]
  exact gcsd_wall_pos hB _ 1 hv hz hzv d

/-- The `U_m` of a positive wall element: `∏_t (1 + y^{t v})^{c_t ⟨m, v⟩}` written as one exponential. -/
theorem posU_one {n : ℕ} {B : Mat n} (hB : IsSkew B) {v : Fin n →₀ ℕ} (hv : v ≠ 0) (c : ℕ → ℕ) (N : ℕ)
    (m : Wt n) :
    (posU hB v c N).val m 1 = expS (∑ t ∈ Icc 1 N, ((c t : ℚ) * pair m v) • logS (1 + ym (t • v))) := by
  have hsp : SuppPar v (posRay v c N) := fun a ha => by
    obtain ⟨s, _, rfl⟩ := posRay_supp c N ha
    exact par_smul v s
  rw [posU, expU_val, expG_one_ray hB hv hsp]
  congr 1
  rw [posRay, map_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht1 : (t : ℚ) ≠ 0 := by
    have := (Finset.mem_Icc.1 ht).1; exact_mod_cast (show t ≠ 0 by omega)
  rw [map_smul, euler_liH, pair_nsmul, smul_smul]
  congr 1
  push_cast
  field_simp

end QuiverMutation.Positivity
