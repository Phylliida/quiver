import QuiverMutation.DyadicDecide.Guarantee
import QuiverMutation.DyadicDecide.Complete

/-!
# `HeightsOK`: `_heights` gives the descent a chamber at every precision (DYAD2)

At the selected order of a positive wild instance, for every `bits ∈ [1, limit]`, `heightsD e bits = some w`
(`heightsD_spec`), and
* `bits < limit`: `φ = (2^bits/size) x` is within `3/4` of `w`, positive on the sign-adjusted cap frame vectors
  (`x = κ ψ_Sage`, `xRow_eq_beacon`, `gvec_pos`), so the frame is a chamber (`chamber_of_capSetup`), and `φ` vanishes
  on `ker(U + Uᵀ)` (`eigrow_rad`);
* `bits = limit`: `w` itself is positive on the frame (`guarantee`, `2^limit > 2n·capE`).
-/

namespace QuiverMutation.Dyadic

open Matrix

variable {n : ℕ}

/-- `2^limit > 2n·capE n β`. -/
lemma limit_big (B : Mat n) : 2 * n * (capE n (maxAbs B) : ℝ) < 2 ^ limitD B := by
  have h1 := Nat.lt_size_self (2 * n)
  have h2 := Nat.lt_size_self (n * (1 + maxAbs B))
  have : 2 * n * capE n (maxAbs B) < 2 ^ limitD B := by
    unfold limitD capE
    rw [pow_add, mul_comm (capExp n), pow_mul]
    calc 2 * n * (n * (1 + maxAbs B)) ^ capExp n
        ≤ 2 * n * (2 ^ Nat.size (n * (1 + maxAbs B))) ^ capExp n := by gcongr
      _ < 2 ^ Nat.size (2 * n) * (2 ^ Nat.size (n * (1 + maxAbs B))) ^ capExp n :=
          Nat.mul_lt_mul_of_pos_right h1 (by positivity)
  exact_mod_cast this

/-- **`HeightsOK`.** -/
theorem heightsOK : HeightsOK := by
  intro n B B0 hB hskew hup hconn hwild sd ks π hks σ e hsel hex hΛ L hL bits hb1 hbL
  obtain ⟨e', he', heU, heUi, -, -, hrp0, hrm0, heps, hq⟩ := exactOrder_complete hskew hup hconn hwild sd hL.1
  obtain rfl : e' = e := Option.some.inj (he'.symm.trans hex)
  have hgram : Lᵀ * companion B0 * L = e'.U := by rw [heU]; exact hL.1
  have hU : IsUnitri e'.U := by rw [heU]; exact companion_isUnitri _
  have hUi : e'.Ui * e'.U = 1 := by rw [heUi, heU]; exact companionInv_mul _
  have hepsR : (e'.eps : ℝ) ≠ 0 := by rcases heps with h | h <;> rw [h] <;> norm_num
  have hrp : ∃ a, LP.eval sd.ρ (lpRow e' a) ≠ 0 := by
    obtain ⟨a, ha⟩ := hrp0
    exact ⟨a, by rw [show lpRow e' a = lpPoly e'.U e'.rp a from rfl, lp_eval sd]; exact ha⟩
  have hrm : ∃ a, LP.eval sd.ρ (lmRow e' a) ≠ 0 := by
    obtain ⟨a, ha⟩ := hrm0
    refine ⟨a, ?_⟩
    rw [show lmRow e' a = LP.scale e'.eps (lmPoly e'.U e'.rm a) from rfl, lp_eval_scale, lm_eval sd]
    exact mul_ne_zero hepsR (mul_ne_zero (pow_ne_zero _ (by linarith [sd.one_lt])) ha)
  obtain ⟨w, pr, size, hpr, hw, hsize, -, hj, hround⟩ := heightsD_spec hskew hup sd hgram hU hrp hrm bits
  obtain ⟨-, -, hlam⟩ := selectD_sound hsel
  have hP0 : lamP e' sd.ρ ≠ 0 := fun h => by
    obtain ⟨a, ha⟩ := hrp; exact ha (congrFun h a)
  have hM0 : lamM e' sd.ρ ≠ 0 := fun h => by
    obtain ⟨a, ha⟩ := hrm; exact ha (congrFun h a)
  obtain ⟨vp0, vm0, a, b, -, ep, em, ha, hb, hPa, hMb, hin, ⟨S⟩⟩ :=
    capSetup_of_selected hskew hup hconn hwild sd hks hΛ hL heU hlam hP0 hM0
  obtain ⟨pr', i, j, hpr', hi, hj', -, -, hev⟩ := pairsOf_some hskew hup sd hgram hU hrp hrm
  obtain rfl : pr' = pr := Option.some.inj (hpr'.symm.trans hpr)
  have hxb := xRow_eq_beacon hskew hup sd hgram hU hUi heps hq ep em ha hb hPa hMb hi hj' hev
  set κ := UserImpl.sageS n * a * |b| with hκdef
  have hκ : κ ≠ 0 := mul_ne_zero (mul_ne_zero (UserImpl.sageS_pos n).ne' ha) (abs_ne_zero.2 hb)
  obtain ⟨k, wf, hk, hcut, hw', hwpos, -, -⟩ :=
    axis_chamber S.hskew0 S.hup0 S.hconn0 S.hwild0 S.sd S.hu S.hugen
  have hgpos := S.gvec_pos hwpos
  set sg : ℤ := if 0 < κ then 1 else -1 with hsgdef
  have hsg : sg = 1 ∨ sg = -1 := by rw [hsgdef]; split_ifs <;> simp
  have hκs : (sg : ℝ) * κ = |κ| := by
    rw [hsgdef]; split_ifs with h
    · simp [abs_of_pos h]
    · push_cast; rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 h) hκ)]; ring
  have hxpos : ∀ v, 0 < ev (xRow pr' sd.ρ) (sg • S.gvec wf v) := by
    intro v
    rw [ev_smul, hxb]
    have : ev (κ • UserImpl.beaconOfR (companionAt B σ) (UserImpl.sageS n) vp0 vm0) (S.gvec wf v) =
        κ * ev (UserImpl.beaconOfR (companionAt B σ) (UserImpl.sageS n) vp0 vm0) (S.gvec wf v) := by
      simp only [ev, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [heU, this, ← mul_assoc, hκs]
    exact mul_pos (abs_pos.2 hκ) (hgpos v)
  refine ⟨w, hw, ?_⟩
  by_cases hlt : bits < limitD B
  · set c : ℝ := 2 ^ bits / size with hc
    have hc0 : 0 < c := by rw [hc]; positivity
    refine ⟨c • xRow pr' sd.ρ, ?_, fun k => ?_, fun _ x hx => ?_⟩
    · rw [heU]
      refine chamber_of_capSetup S hk hw' hsg (fun v => ?_)
      have : ev (c • xRow pr' sd.ρ) (sg • S.gvec wf v) = c * ev (xRow pr' sd.ρ) (sg • S.gvec wf v) := by
        simp only [ev, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [this]; exact mul_pos hc0 (hxpos v)
    · rw [if_pos hlt]
      have h := hround k
      simp only [Pi.smul_apply, smul_eq_mul, hc]
      have e1 : (2 : ℝ) ^ bits / size * xRow pr' sd.ρ k = 2 ^ bits * xRow pr' sd.ρ k / size := by ring
      rw [e1]; push_cast; linarith
    · -- `φ` vanishes on `ker(U + Uᵀ)`
      have hP := eigrow_rad hU (by linarith [sd.one_lt] : sd.ρ ≠ 1)
        (lamP_eig hskew hup sd hgram hU) hx
      have hM := eigrow_rad hU (by have := inv_lt_one_of_one_lt₀ sd.one_lt; linarith : sd.ρ⁻¹ ≠ 1)
        (lamM_eig hskew hup sd hgram hU) hx
      have hx' : ev (xRow pr' sd.ρ) x = tR n * |LP.eval sd.ρ (lmRow e' j)| * (lamP e' sd.ρ ⬝ᵥ vR x) +
          |LP.eval sd.ρ (lpRow e' i)| * (lamM e' sd.ρ ⬝ᵥ vR x) := by
        simp only [ev, xRow, (hev _).1, (hev _).2, dotProduct, lamP, lamM, vR, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      have : ev (c • xRow pr' sd.ρ) x = c * ev (xRow pr' sd.ρ) x := by
        simp only [ev, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [this, hx', hP, hM]; ring
  · have hbeq : bits = limitD B := le_antisymm hbL (not_lt.1 hlt)
    refine ⟨fun i => (w i : ℝ), ?_, fun k => by rw [if_neg hlt]; simp, fun h => absurd h hlt⟩
    rw [heU]
    refine chamber_of_capSetup S hk hw' hsg (fun v => ?_)
    have hbits : 2 * n * (capE n (maxAbs B) : ℝ) < 2 ^ bits := by rw [hbeq]; exact limit_big B
    have hx : xRow pr' sd.ρ = κ • UserImpl.beaconOfR (companionAt B σ) (UserImpl.sageS n) vp0 vm0 := by
      rw [hxb, heU]
    exact guarantee S hin hk hcut hw' hwpos hκ hx hbits (by
      have := hsize; exact this) hj hround v

end QuiverMutation.Dyadic
