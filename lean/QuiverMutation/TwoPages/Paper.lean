import QuiverMutation.TwoPages.Order

/-! Cross-check against the stated §4 constants, for the canonical two
adjugate directions used by the program. The program actually tests a
*smaller* window, so the coarse paper bound need never be constructed. -/
namespace QuiverMutation.TwoPages
open Plane Matrix
variable {n s : ℕ} {B Q L : Mat n} {o : Equiv.Perm (Fin n)}

def paperR (n s : ℕ) : ℕ := (2 ^ ((n+s+2)^8)) ^ (10*n)

lemma cap_le_paper (hn : 1 ≤ n) : cap n s ≤ paperR n s := by
  rw [cap,paperR,←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  let z := n+s+2
  have hz : 2 ≤ z := by unfold z;omega
  have h2 : z ≤ z^3 := Nat.le_self_pow (by decide) _
  have hs : s+1 ≤ z := by unfold z;omega
  have h3 : n^2*z ≤ z^3 := by
    rw [pow_succ z 2];gcongr;unfold z;omega
  have h4 : 8*z^3 ≤ z^8 := by
    calc 8*z^3 ≤ z^5*z^3 := Nat.mul_le_mul_right _
            ((by decide : 8 ≤ 2^5).trans (Nat.pow_le_pow_left hz _))
         _ = z^8 := by ring
  calc boxExp n s = 2+n*(6+6*z+(s+1)+60*(n^2*z)) := by unfold boxExp z;ring
       _ ≤ n*(2+(6+6*z+(s+1)+60*(n^2*z))) := by rw [Nat.mul_add n 2];omega
       _ ≤ n*(10*z^8) := Nat.mul_le_mul_left _ (by omega)
       _ = (n+s+2)^8*(10*n) := by unfold z;ring

lemma H_le_paper (hn : 2 ≤ n) (β : ℕ) :
    (H0 n β : ℝ)^(2*n) * (H0 n β : ℝ)^2 ≤ (paperR n β.size : ℝ) := by
  refine (H_le hn β).trans (Nat.cast_le.mpr ?_)
  apply (M0_le hn β).trans
  exact cap_le_paper (by omega)

private lemma paper_bounds {β : ℕ} (hn : 2 ≤ n) (h : (1:ℝ) ≤ H0 n β) :
    (H0 n β:ℝ)^2 ≤ (paperR n β.size:ℝ) ∧ (H0 n β:ℝ)^(2*n) ≤ (paperR n β.size:ℝ) := by
  have le := H_le_paper hn β
  constructor
  · refine le_trans ?_ le
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ h)
  · refine le_trans ?_ le
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h)

/-- Bounds on a specified good trial; the chart carries the change of basis. -/
private lemma window_of_good {U : Mat n} {φ : Fin n → ℝ} {β : ℕ}
    (g : Good U φ β) :
    let R : ℝ := paperR n β.size
    (∀ i, |φ i| ≤ R) ∧ (∀ v, IsRealRoot (cartan g.C.Q) (g.C.L *ᵥ v) → 1/R ≤ |ev φ v|) := by
  obtain ⟨u,l⟩ := paper_bounds g.rank g.strict.one
  refine ⟨fun i => (g.strict.upper i).trans u,?_⟩
  intro v hv
  have hp : 0 < paperR n β.size := by unfold paperR;positivity
  apply (div_le_iff₀ (by exact_mod_cast hp : (0:ℝ) < paperR n β.size)).mpr
  exact (g.strict.lower hv).trans (mul_le_mul_of_nonneg_left l (abs_nonneg _))

/-- In the selected strict chart the lower bound holds on every real
root, not just the columns inspected along a particular descent path. -/
theorem paper_window (hq : Base Q) (sd : SpectralData Q) (tr : IsTransport Q (companionAt B o) L)
    (a : Fin n) : ∃ j : Fin (n+1),
      let φ := line (companionAt B o) a sd.ρ (point sd.ρ j)
      let R : ℝ := paperR n (maxAbs B).size
      ∃ C : Chart (companionAt B o) φ,
        (∀ i, |φ i| ≤ R) ∧ (∀ v, IsRealRoot (cartan C.Q) (C.L *ᵥ v) → 1/R ≤ |ev φ v|) := by
  obtain ⟨j,⟨g⟩⟩ := good_trial hq sd tr a
  exact ⟨j,g.C,window_of_good g⟩

/-- §§4–5 with one witness: the index enjoying the literal paper bounds
also succeeds in the executable strict reduction. No sign test on the
chosen order is needed here: the statement concerns only frame recovery,
not the separate seed criterion. -/
theorem paper_trial (hb : IsSkew B) (co : IsConnected B) (hq : Base Q) (sd : SpectralData Q)
    (tr : IsTransport Q (companionAt B o) L) (a : Fin n) : ∃ j : Fin (n+1),
      let U := companionAt B o
      let φ := line U a sd.ρ (point sd.ρ j)
      let R : ℝ := paperR n (maxAbs B).size
      (trialC U (maxAbs B) a (Bit.data U) (Laurent.anchorSigns U a a) j).val = true ∧
      ∃ C : Chart U φ,
        (∀ i, |φ i| ≤ R) ∧ (∀ v, IsRealRoot (cartan C.Q) (C.L *ᵥ v) → 1/R ≤ |ev φ v|) := by
  obtain ⟨j,⟨g⟩⟩ := good_trial hq sd tr a
  refine ⟨j, (trial_true ..).mpr ?_, g.C, window_of_good g⟩
  have ht : IsUnitri (companionAt B o) := companion_isUnitri _
  have ready := device_ready hq sd tr.1 ht g
  obtain ⟨V,hv,hc⟩ := strict_reduce ht g ready.ex (by
    rw [DecideW.transpose_sub_companionAt hb];exact isConnected_relabel co o)
  let β := maxAbs B
  let q := device (companionAt B o) β.size a j
  exact ⟨V, ((recover_sim (scratch n β.size) _ q β).up ⟨_,ready⟩ V hv).1,hc⟩
end QuiverMutation.TwoPages
