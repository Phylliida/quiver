import Mathlib

/-!
# Theorem N, Lemma 6.2 / Lemma 5.2 (n⁵ version): fairness-based certificate propagation

`docs/lean-ug/LINN-BLUEPRINT.md` §5. Abstract form over one segment of a group: completed reset phases
`[s a, t a)`, `a < m`, a firing record (`fired x : Option ι`, amplitudes `amp x > 0`), the pairings `p x u` of the
tracked root with the (fixed) root at position `u`, and for each reset its pattern `K a` with an anchor `anc a`
and BFS data (`dist a`, predecessor `nb a`) inside the pattern. The hypotheses (`SegHyp`) are what the strategy
provides:
* `self_fire`: a firing at a certified position `u` has amplitude `p_u` and lowers `p_u` by twice that;
* `other`: every other operation does not lower `p_u` (pivots are obtuse to `u`);
* `nbr`: from `s b` on, a firing at `v ∈ K b` raises the pairing at its predecessor by at least its amplitude
  (`⟨γ_u, γ_v⟩ ≤ −1`);
* `pat_fired`: every pattern member fires in its phase (Lemma 1.1); `fair`: fairness with first amplitude at
  least the initial pairing (Lemma 1.1, `LinN.fairness`);
* `anchor`: **each reset's anchor** has total amplitude `≤ M` from its phase to the end (Lemma 4.2 of the n⁵ part;
  in the n⁶ version a common anchor with `(6.3)`).

* `propagate`: a depth-`d` certificate (`ampSum u (s a) (t (m−1−d)) ≤ 4^d M`, `u ∈ K a`) and a later reset `b`
  with `b + d + 2 ≤ m` give its pattern neighbour `v` a depth-`(d+1)` certificate: the `4C_d` estimate.
* **`cert_count`**: at most `10n + 10` resets have some `v ∈ K a` with `T_v(R_a) > 4⁹M` (`n = |ι|`; `≤ 20n`).
-/

namespace QuiverMutation.LinN

open Finset

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Total firing amplitude at `u` on `[x, y)`. -/
def ampSum (fired : ℕ → Option ι) (amp : ℕ → ℤ) (u : ι) (x y : ℕ) : ℤ :=
  ∑ z ∈ Ico x y, if fired z = some u then amp z else 0

/-- The hypotheses on a segment. -/
structure SegHyp (m : ℕ) (s t : ℕ → ℕ) (T : ℕ) (fired : ℕ → Option ι) (amp : ℕ → ℤ) (p : ℕ → ι → ℤ)
    (K : ℕ → Finset ι) (anc : ℕ → ι) (dist : ℕ → ι → ℕ) (nb : ℕ → ι → ι) (M : ℤ) : Prop where
  st : ∀ a < m, s a ≤ t a
  ts : ∀ a, a + 1 < m → t a ≤ s (a + 1)
  tT : ∀ a < m, t a ≤ T
  amp_pos : ∀ x, x < T → ∀ u, fired x = some u → 0 < amp x
  self_fire : ∀ a < m, ∀ u ∈ K a, ∀ x, s a ≤ x → x < T → fired x = some u →
    amp x = p x u ∧ p (x + 1) u = p x u - 2 * amp x
  other : ∀ a < m, ∀ u ∈ K a, ∀ x, s a ≤ x → x < T → fired x ≠ some u → p x u ≤ p (x + 1) u
  nbr : ∀ b < m, ∀ v ∈ K b, 0 < dist b v → ∀ x, s b ≤ x → x < T → fired x = some v →
    p x (nb b v) + amp x ≤ p (x + 1) (nb b v)
  pat_fired : ∀ a < m, ∀ u ∈ K a, ∃ x, s a ≤ x ∧ x < t a ∧ fired x = some u
  fair : ∀ c < m, ∀ a ≤ c, ∀ u ∈ K a, 0 < p (s c) u →
    ∃ x, s c ≤ x ∧ x < t c ∧ fired x = some u ∧ p (s c) u ≤ amp x
  anc_mem : ∀ b < m, anc b ∈ K b
  dist_anc : ∀ b < m, dist b (anc b) = 0
  dist0 : ∀ b < m, ∀ v ∈ K b, dist b v = 0 → v = anc b
  dist_le : ∀ b < m, ∀ v ∈ K b, dist b v ≤ 9
  nb_mem : ∀ b < m, ∀ v ∈ K b, 0 < dist b v → nb b v ∈ K b ∧ dist b (nb b v) + 1 = dist b v
  anchor : ∀ b < m, ampSum fired amp (anc b) (s b) T ≤ M

variable {m : ℕ} {s t : ℕ → ℕ} {T : ℕ} {fired : ℕ → Option ι} {amp : ℕ → ℤ} {p : ℕ → ι → ℤ}
  {K : ℕ → Finset ι} {anc : ℕ → ι} {dist : ℕ → ι → ℕ} {nb : ℕ → ι → ι} {M : ℤ}

/-! ### Amplitude sums -/

section Sums

variable (h : SegHyp m s t T fired amp p K anc dist nb M)
include h

lemma SegHyp.ampSum_nonneg {u : ι} {x y : ℕ} (hy : y ≤ T) : 0 ≤ ampSum fired amp u x y :=
  sum_nonneg fun z hz => by
    split_ifs with hf
    · exact (h.amp_pos z (by have := (mem_Ico.1 hz).2; omega) u hf).le
    · exact le_rfl

lemma SegHyp.ampSum_mono {u : ι} {x y x' y' : ℕ} (hx : x' ≤ x) (hy : y ≤ y') (hy' : y' ≤ T) :
    ampSum fired amp u x y ≤ ampSum fired amp u x' y' := by
  unfold ampSum
  refine sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico hx hy) fun z hz _ => ?_
  split_ifs with hf
  · exact (h.amp_pos z (by have := (mem_Ico.1 hz).2; omega) u hf).le
  · exact le_rfl

lemma SegHyp.amp_le_ampSum {u : ι} {x y z : ℕ} (hz1 : x ≤ z) (hz2 : z < y) (hy : y ≤ T) (hf : fired z = some u) :
    amp z ≤ ampSum fired amp u x y := by
  have := single_le_sum (f := fun z => if fired z = some u then amp z else 0) (fun z hz => by
    simp only; split_ifs with hf'
    · exact (h.amp_pos z (by have := (mem_Ico.1 hz).2; omega) u hf').le
    · exact le_rfl) (mem_Ico.2 ⟨hz1, hz2⟩)
  simpa [hf] using this

lemma SegHyp.t_mono {a c : ℕ} (hac : a ≤ c) (hc : c < m) : t a ≤ t c := by
  induction c, hac using Nat.le_induction with
  | base => exact le_rfl
  | succ c hc' ih => exact (ih (by omega)).trans ((h.ts c (by omega)).trans (h.st (c + 1) hc))

lemma SegHyp.t_le_s {a b : ℕ} (hab : a < b) (hb : b < m) : t a ≤ s b := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  exact (h.t_mono (by omega : a ≤ b') (by omega)).trans (h.ts b' hb)

lemma SegHyp.s_mono {a b : ℕ} (hab : a ≤ b) (hb : b < m) : s a ≤ s b := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (h.st a (by omega)).trans (h.t_le_s hlt hb)

end Sums

/-! ### Propagation -/

lemma exists_last' {P : ℕ → Prop} [DecidablePred P] {x y : ℕ} (hex : ∃ z, x ≤ z ∧ z < y ∧ P z) :
    ∃ z, x ≤ z ∧ z < y ∧ P z ∧ ∀ z', z < z' → z' < y → ¬ P z' := by
  have hne : ((Ico x y).filter P).Nonempty := by
    obtain ⟨z, h1, h2, h3⟩ := hex; exact ⟨z, by simp [h1, h2, h3]⟩
  set w := ((Ico x y).filter P).max' hne
  have hw := max'_mem _ hne
  simp only [mem_filter, mem_Ico] at hw
  refine ⟨w, hw.1.1, hw.1.2, hw.2, fun z' h1 h2 hp => ?_⟩
  have : z' ≤ w := le_max' _ z' (by simp [hp, h2, le_trans hw.1.1 h1.le])
  omega

/-- **The propagation rule** (`4C_d`). -/
theorem propagate (h : SegHyp m s t T fired amp p K anc dist nb M) (hM : 0 ≤ M) {u v : ι} {a b d : ℕ}
    (hab : a < b) (hbd : b + d + 2 ≤ m) (huK : u ∈ K a)
    (hcert : ampSum fired amp u (s a) (t (m - 1 - d)) ≤ 4 ^ d * M) (hvK : v ∈ K b) (hdv : 0 < dist b v)
    (hnb : nb b v = u) : ampSum fired amp v (s b) (t (m - 2 - d)) ≤ 4 ^ (d + 1) * M := by
  classical
  set c := m - 1 - d with hc
  set C := 4 ^ d * M with hC
  have hC0 : 0 ≤ C := mul_nonneg (by positivity) hM
  have ham : a < m := by omega
  have hcm : c < m := by omega
  have htc : t c ≤ T := h.tT c hcm
  have huv : u ≠ v := by
    intro e; have := (h.nb_mem b (by omega) v hvK hdv).2; rw [hnb, e] at this; omega
  -- (6.4) `p_u(t_a) ≥ −C`
  have h64 : -C ≤ p (t a) u := by
    obtain ⟨x, hx1, hx2, hx3, hx4⟩ := exists_last' (P := fun z => fired z = some u) (h.pat_fired a ham u huK)
    have hxT : x < T := lt_of_lt_of_le hx2 (h.tT a ham)
    obtain ⟨hamp, hp⟩ := h.self_fire a ham u huK x hx1 hxT hx3
    have hmono : ∀ y, x + 1 ≤ y → y ≤ t a → p (x + 1) u ≤ p y u := by
      intro y hy hyt
      induction y, hy using Nat.le_induction with
      | base => exact le_rfl
      | succ y hy ih =>
        exact (ih (by omega)).trans (h.other a ham u huK y (by omega)
          (by have := h.tT a ham; omega) (hx4 y (by omega) (by omega)))
    have hle : amp x ≤ C :=
      (h.amp_le_ampSum hx1 (lt_of_lt_of_le hx2 (h.t_mono (by omega) hcm)) htc hx3).trans hcert
    have := hmono (t a) (by omega) le_rfl
    linarith
  -- (6.5) `p_u(s_c) ≤ C`
  have h65 : p (s c) u ≤ C := by
    by_cases hpos : 0 < p (s c) u
    · obtain ⟨x, hx1, hx2, hx3, hx4⟩ := h.fair c hcm a (by omega) u huK hpos
      have := h.amp_le_ampSum (le_trans (h.s_mono (a := a) (b := c) (by omega) hcm) hx1) hx2 htc hx3
      linarith
    · linarith
  -- telescoping on `[t a, s c)`
  have hta : t a ≤ s c := h.t_le_s (by omega) hcm
  have hsT : s c ≤ T := (h.st c hcm).trans htc
  set gain : ℕ → ℤ := fun x => (if fired x = some v ∧ s b ≤ x then amp x else 0) -
    2 * (if fired x = some u then amp x else 0)
  have hstep : ∀ x, t a ≤ x → x < s c → gain x ≤ p (x + 1) u - p x u := by
    intro x hx1 hx2
    have hsa : s a ≤ x := (h.st a ham).trans hx1
    have hxT : x < T := by omega
    by_cases hfu : fired x = some u
    · have hfv : ¬ (fired x = some v ∧ s b ≤ x) := fun hh => huv (Option.some_injective _ (hfu.symm.trans hh.1))
      obtain ⟨-, hp⟩ := h.self_fire a ham u huK x hsa hxT hfu
      simp only [gain]; rw [if_neg hfv, if_pos hfu]; linarith
    · by_cases hfv : fired x = some v ∧ s b ≤ x
      · have := h.nbr b (by omega) v hvK hdv x hfv.2 hxT hfv.1
        rw [hnb] at this
        simp only [gain]; rw [if_pos hfv, if_neg hfu]; linarith
      · have := h.other a ham u huK x hsa hxT hfu
        simp only [gain]; rw [if_neg hfv, if_neg hfu]; linarith
  have htel : ∑ x ∈ Ico (t a) (s c), gain x ≤ p (s c) u - p (t a) u := by
    have key : ∀ y, t a ≤ y → y ≤ s c → ∑ x ∈ Ico (t a) y, gain x ≤ p y u - p (t a) u := by
      intro y hy hyc
      induction y, hy using Nat.le_induction with
      | base => simp
      | succ y hy ih =>
        rw [Finset.sum_Ico_succ_top hy]
        have := hstep y hy (by omega)
        have := ih (by omega)
        linarith
    exact key (s c) hta le_rfl
  -- the `v`-amplitude on `[s b, t (c−1))` sits inside the gain
  have hsb : t a ≤ s b := h.t_le_s hab (by omega)
  have htc1 : t (m - 2 - d) ≤ s c := by
    have : m - 2 - d + 1 = c := by omega
    rw [← this]; exact h.ts _ (by omega)
  have hv : ampSum fired amp v (s b) (t (m - 2 - d)) ≤
      ∑ x ∈ Ico (t a) (s c), (if fired x = some v ∧ s b ≤ x then amp x else 0) := by
    unfold ampSum
    calc ∑ z ∈ Ico (s b) (t (m - 2 - d)), (if fired z = some v then amp z else 0)
        = ∑ z ∈ Ico (s b) (t (m - 2 - d)), (if fired z = some v ∧ s b ≤ z then amp z else 0) :=
          sum_congr rfl fun z hz => by
            have := (mem_Ico.1 hz).1
            by_cases hf : fired z = some v <;> simp [hf, this]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico hsb htc1) fun z hz _ => by
          split_ifs with hf
          · exact (h.amp_pos z (by have := (mem_Ico.1 hz).2; omega) v hf.1).le
          · exact le_rfl
  have hu : ∑ x ∈ Ico (t a) (s c), (if fired x = some u then amp x else 0) ≤ C :=
    (h.ampSum_mono (u := u) (h.st a ham) (h.st c hcm) htc).trans hcert
  have hsplit : ∑ x ∈ Ico (t a) (s c), gain x =
      ∑ x ∈ Ico (t a) (s c), (if fired x = some v ∧ s b ≤ x then amp x else 0) -
        2 * ∑ x ∈ Ico (t a) (s c), (if fired x = some u then amp x else 0) := by
    simp only [gain, sum_sub_distrib, mul_sum]
  rw [pow_succ]
  linarith

/-! ### Certificate states -/

/-- A certificate state: depth and acquisition index. -/
abbrev CState (ι : Type*) := ι → Option (ℕ × ℕ)

/-- The depth (`10` for an uncertified position). -/
def depth (σ : CState ι) (u : ι) : ℕ := match σ u with
  | some x => x.1
  | none => 10

lemma depth_some {σ : CState ι} {u : ι} {d a : ℕ} (h : σ u = some (d, a)) : depth σ u = d := by
  simp [depth, h]

lemma depth_lt_ten {σ : CState ι} {u : ι} (h : depth σ u < 10) : ∃ a, σ u = some (depth σ u, a) := by
  unfold depth at *
  cases hσ : σ u with
  | none => rw [hσ] at h; simp at h
  | some x => exact ⟨x.2, by simp⟩

/-- A position violates the BFS bound in reset `b`. -/
def Viol (K : ℕ → Finset ι) (dist : ℕ → ι → ℕ) (σ : CState ι) (b : ℕ) (v : ι) : Prop :=
  v ∈ K b ∧ dist b v < depth σ v

open Classical in
/-- A violating position of minimal distance. -/
noncomputable def minViol (K : ℕ → Finset ι) (dist : ℕ → ι → ℕ) (σ : CState ι) (b : ℕ)
    (hex : ∃ v, Viol K dist σ b v) : ι :=
  have hk : ∃ k, ∃ v, Viol K dist σ b v ∧ dist b v = k := let ⟨v, hv⟩ := hex; ⟨_, v, hv, rfl⟩
  Classical.choose (Nat.find_spec hk)

lemma minViol_spec {σ : CState ι} {b : ℕ} (hex : ∃ v, Viol K dist σ b v) :
    Viol K dist σ b (minViol K dist σ b hex) ∧
      ∀ w, Viol K dist σ b w → dist b (minViol K dist σ b hex) ≤ dist b w := by
  classical
  have hk : ∃ k, ∃ v, Viol K dist σ b v ∧ dist b v = k := let ⟨v, hv⟩ := hex; ⟨_, v, hv, rfl⟩
  have hs := Classical.choose_spec (Nat.find_spec hk)
  refine ⟨hs.1, fun w hw => ?_⟩
  unfold minViol
  rw [hs.2]
  exact Nat.find_min' hk ⟨w, hw, rfl⟩

open Classical in
/-- Processing reset `b` (only for `b + 11 ≤ m`). -/
noncomputable def cstep (m : ℕ) (K : ℕ → Finset ι) (anc : ℕ → ι) (dist : ℕ → ι → ℕ) (nb : ℕ → ι → ι)
    (b : ℕ) (σ : CState ι) : CState ι :=
  if b + 11 ≤ m then
    if depth σ (anc b) ≠ 0 then Function.update σ (anc b) (some (0, b))
    else if hex : ∃ v, Viol K dist σ b v then
      Function.update σ (minViol K dist σ b hex)
        (some (depth σ (nb b (minViol K dist σ b hex)) + 1, b))
    else σ
  else σ

/-- The certificate state after processing the resets `< b`. -/
noncomputable def cstate (m : ℕ) (K : ℕ → Finset ι) (anc : ℕ → ι) (dist : ℕ → ι → ℕ) (nb : ℕ → ι → ι) :
    ℕ → CState ι
  | 0 => fun _ => none
  | b + 1 => cstep m K anc dist nb b (cstate m K anc dist nb b)

/-- A reset is exceptional: its anchor gets a certificate, or a position improves. -/
def Exc (m : ℕ) (K : ℕ → Finset ι) (anc : ℕ → ι) (dist : ℕ → ι → ℕ) (nb : ℕ → ι → ι) (b : ℕ) : Prop :=
  b + 11 ≤ m ∧ (depth (cstate m K anc dist nb b) (anc b) ≠ 0 ∨
    ∃ v, Viol K dist (cstate m K anc dist nb b) b v)

/-- Valid certificate states. -/
def Valid (m : ℕ) (s t : ℕ → ℕ) (fired : ℕ → Option ι) (amp : ℕ → ℤ) (K : ℕ → Finset ι) (M : ℤ)
    (b : ℕ) (σ : CState ι) : Prop :=
  ∀ u d a, σ u = some (d, a) → d ≤ 9 ∧ a < b ∧ a + d + 1 ≤ m ∧ u ∈ K a ∧
    ampSum fired amp u (s a) (t (m - 1 - d)) ≤ 4 ^ d * M

lemma depth_le_ten {b : ℕ} {σ : CState ι} (hv : Valid m s t fired amp K M b σ) (u : ι) : depth σ u ≤ 10 := by
  unfold depth
  cases hσ : σ u with
  | none => simp
  | some x => have := (hv u x.1 x.2 (by rw [hσ])).1; simp; omega

section Process

variable (h : SegHyp m s t T fired amp p K anc dist nb M) (hM : 0 ≤ M)
include h hM

theorem cstate_valid : ∀ b, Valid m s t fired amp K M b (cstate m K anc dist nb b) := by
  classical
  intro b
  induction b with
  | zero => intro u d a hσ; simp [cstate] at hσ
  | succ b ih =>
    set σ := cstate m K anc dist nb b with hσdef
    show Valid m s t fired amp K M (b + 1) (cstep m K anc dist nb b σ)
    have weaken : ∀ u d a, σ u = some (d, a) → d ≤ 9 ∧ a < b + 1 ∧ a + d + 1 ≤ m ∧ u ∈ K a ∧
        ampSum fired amp u (s a) (t (m - 1 - d)) ≤ 4 ^ d * M := by
      intro u d a hu
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih u d a hu
      exact ⟨h1, by omega, h3, h4, h5⟩
    unfold cstep
    split_ifs with hb hA hex
    · -- the anchor certificate
      intro u d a hu
      by_cases hua : u = anc b
      · subst hua
        rw [Function.update_self] at hu
        cases hu
        refine ⟨by omega, by omega, by omega, h.anc_mem b (by omega), ?_⟩
        simp only [pow_zero, one_mul, Nat.sub_zero]
        exact (h.ampSum_mono le_rfl (h.tT _ (by omega)) le_rfl).trans (h.anchor b (by omega))
      · rw [Function.update_of_ne hua] at hu; exact weaken u d a hu
    · -- propagation to the minimal violator
      intro u d a hu
      obtain ⟨⟨hvK, hvd⟩, hmin⟩ := minViol_spec hex
      set v := minViol K dist σ b hex with hvdef
      by_cases huv : u = v
      · rw [huv, Function.update_self] at hu
        rw [huv]
        cases hu
        have hA0 : depth σ (anc b) = 0 := by simpa using hA
        have hdv : 0 < dist b v := by
          by_contra h0
          have := h.dist0 b (by omega) v hvK (by omega)
          rw [this, hA0] at hvd; omega
        obtain ⟨hwK, hwd⟩ := h.nb_mem b (by omega) v hvK hdv
        set w := nb b v
        have hwnv : ¬ Viol K dist σ b w := fun hw => by have := hmin w hw; omega
        have hdw : depth σ w ≤ dist b w := by
          by_contra hc; exact hwnv ⟨hwK, by omega⟩
        have hdv9 := h.dist_le b (by omega) v hvK
        obtain ⟨a', ha'⟩ := depth_lt_ten (σ := σ) (u := w) (by omega)
        obtain ⟨-, ha'b, -, hwKa, hcert⟩ := ih w _ a' ha'
        have hp := propagate h hM (u := w) (v := v) (d := depth σ w) ha'b (by omega) hwKa hcert hvK hdv rfl
        refine ⟨by omega, by omega, by omega, hvK, ?_⟩
        rw [show m - 1 - (depth σ w + 1) = m - 2 - depth σ w by omega]
        exact hp
      · rw [Function.update_of_ne huv] at hu; exact weaken u d a hu
    · exact weaken
    · exact weaken

/-- **Good resets**: a processed reset that is not exceptional has `T_v ≤ 4⁹M` on its pattern. -/
theorem good_of_not_exc {b : ℕ} (hb : b + 11 ≤ m) (hne : ¬ Exc m K anc dist nb b) :
    ∀ v ∈ K b, ampSum fired amp v (s b) (t b) ≤ 4 ^ 9 * M := by
  classical
  intro v hv
  set σ := cstate m K anc dist nb b
  have hnv : ¬ Viol K dist σ b v := fun hh => hne ⟨hb, Or.inr ⟨v, hh⟩⟩
  have hd : depth σ v ≤ dist b v := by by_contra hc; exact hnv ⟨hv, by omega⟩
  have hd9 := h.dist_le b (by omega) v hv
  obtain ⟨a, ha⟩ := depth_lt_ten (σ := σ) (u := v) (by omega)
  obtain ⟨-, hab, -, -, hcert⟩ := cstate_valid h hM b v _ a ha
  have h1 : ampSum fired amp v (s b) (t b) ≤ ampSum fired amp v (s a) (t (m - 1 - depth σ v)) :=
    h.ampSum_mono (h.s_mono hab.le (by omega)) (h.t_mono (by omega) (by omega)) (h.tT _ (by omega))
  have h2 : (4 : ℤ) ^ depth σ v * M ≤ 4 ^ 9 * M :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hM
  linarith

/-- The potential `Φ = Σ_u (10 − depth u)`. -/
noncomputable def Phi (σ : CState ι) : ℕ := ∑ u, (10 - depth σ u)

omit h hM in
lemma Phi_update {σ : CState ι} {w : ι} {x : ℕ × ℕ} (hx : x.1 < depth σ w) (hle : depth σ w ≤ 10) :
    Phi σ + 1 ≤ Phi (Function.update σ w (some x)) := by
  classical
  unfold Phi
  rw [← sum_erase_add _ _ (mem_univ w), ← sum_erase_add _ _ (mem_univ w)]
  have hrest : ∑ u ∈ univ.erase w, (10 - depth (Function.update σ w (some x)) u) =
      ∑ u ∈ univ.erase w, (10 - depth σ u) :=
    sum_congr rfl fun u hu => by
      simp only [depth, Function.update_of_ne (ne_of_mem_erase hu)]
  rw [hrest, show depth (Function.update σ w (some x)) w = x.1 by simp [depth]]
  omega

open Classical in
theorem Phi_step (b : ℕ) :
    Phi (cstate m K anc dist nb b) + (if Exc m K anc dist nb b then 1 else 0) ≤
      Phi (cstate m K anc dist nb (b + 1)) := by
  classical
  set σ := cstate m K anc dist nb b with hσdef
  have hval := cstate_valid h hM b
  show Phi σ + _ ≤ Phi (cstep m K anc dist nb b σ)
  by_cases hE : Exc m K anc dist nb b
  · rw [if_pos hE]
    obtain ⟨hb, hcase⟩ := hE
    unfold cstep
    rw [if_pos hb]
    by_cases hA : depth σ (anc b) ≠ 0
    · rw [if_pos hA]
      exact Phi_update (x := (0, b)) (by simp only; omega) (depth_le_ten hval _)
    · rw [if_neg hA]
      have hex : ∃ v, Viol K dist σ b v := hcase.resolve_left hA
      rw [dif_pos hex]
      obtain ⟨⟨hvK, hvd⟩, hmin⟩ := minViol_spec hex
      set v := minViol K dist σ b hex with hvdef
      have hA0 : depth σ (anc b) = 0 := by simpa using hA
      have hdv : 0 < dist b v := by
        by_contra h0
        have := h.dist0 b (by omega) v hvK (by omega)
        rw [this, hA0] at hvd; omega
      obtain ⟨hwK, hwd⟩ := h.nb_mem b (by omega) v hvK hdv
      have hwnv : ¬ Viol K dist σ b (nb b v) := fun hw => by have := hmin _ hw; omega
      have hdw : depth σ (nb b v) ≤ dist b (nb b v) := by
        by_contra hc; exact hwnv ⟨hwK, by omega⟩
      exact Phi_update (x := (depth σ (nb b v) + 1, b)) (by simp only; omega) (depth_le_ten hval _)
  · rw [if_neg hE, add_zero]
    unfold cstep
    split_ifs with hb hA hex
    · exact absurd ⟨hb, Or.inl hA⟩ hE
    · exact absurd ⟨hb, Or.inr hex⟩ hE
    · exact le_rfl
    · exact le_rfl

end Process

/-- **Lemma 6.2 / 5.2.** At most `10n + 10` resets of the segment have a pattern member with total amplitude
`> 4⁹M` in their phase. -/
theorem cert_count (h : SegHyp m s t T fired amp p K anc dist nb M) (hM : 0 ≤ M) :
    ((range m).filter fun b => ∃ v ∈ K b, 4 ^ 9 * M < ampSum fired amp v (s b) (t b)).card ≤
      10 * Fintype.card ι + 10 := by
  classical
  -- the exceptional resets are counted by the potential
  have hcount : ∀ b, ((range b).filter fun b' => Exc m K anc dist nb b').card ≤
      Phi (cstate m K anc dist nb b) := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [range_add_one, filter_insert]
      have := Phi_step h hM b
      split_ifs at this ⊢ with hE
      · rw [card_insert_of_notMem (by simp)]; omega
      · omega
  have hPhi : ∀ σ : CState ι, Phi σ ≤ 10 * Fintype.card ι := by
    intro σ
    calc Phi σ ≤ ∑ _u : ι, 10 := sum_le_sum fun u _ => Nat.sub_le _ _
      _ = 10 * Fintype.card ι := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
  have hsub : ((range m).filter fun b => ∃ v ∈ K b, 4 ^ 9 * M < ampSum fired amp v (s b) (t b)) ⊆
      ((range m).filter fun b => Exc m K anc dist nb b) ∪ (Ico (m - 10) m) := by
    intro b hb
    obtain ⟨hbm, v, hv, hlt⟩ := by simpa only [mem_filter, mem_range] using hb
    rw [mem_union, mem_filter, mem_range, mem_Ico]
    by_cases h11 : b + 11 ≤ m
    · left
      refine ⟨hbm, ?_⟩
      by_contra hne
      have := good_of_not_exc h hM h11 hne v hv
      omega
    · right; omega
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ((range m).filter fun b => Exc m K anc dist nb b).card + (Ico (m - 10) m).card := card_union_le _ _
    _ ≤ 10 * Fintype.card ι + 10 := by
        have := (hcount m).trans (hPhi _)
        rw [Nat.card_Ico]; omega

end QuiverMutation.LinN
