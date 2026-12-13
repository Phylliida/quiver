import QuiverMutation.SimpleDesc.PhaseCount

/-!
# PHASE: termination with an explicit polynomial fuel (`PHASE-PROOF.md` §8, §10)

* `bin22 v = ⌊log₂ v²²⌋`: a drop `32 v' ≤ 31 v` lowers it (`2·31²² < 32²²`), and `bin22 v < 22 Z` for
  `v < 2^Z` (Lemma 8.1).
* `Phi E h = (n + 1)·Σ_j bin22(h_j) + psi E h`, where `psi` counts the labels at least as tall as the target if the
  step is a call. **Every outer iteration lowers `Phi`** (`Phi_step`): drops lower the bins; a call that ends
  exhausted (a non-drop) is followed by a close-pair move (`psi = 0`) or by a call whose target height is at least
  the old one (**Lemma 8.2**, `lemma82`), which lowers `psi`.
* `descendPh_terminates` (**§10, item 1**): with the inner fuels `phaseFuel n Z` and outer fuel
  `22·n·(n+1)·Z + n + 1`, PHASE never runs out of fuel when `|h₀ j| < 2^Z`. `phase_total_le`: the product of the
  outer fuel and the phases per call is `≤ 520766·n³·Z²`.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset

variable {n : ℕ}

/-! ### Bins -/

/-- `⌊log₂ v²²⌋`. -/
def bin22 (v : ℤ) : ℕ := Nat.log 2 (v.toNat ^ 22)

lemma bin22_mono {v w : ℤ} (h : v ≤ w) : bin22 v ≤ bin22 w :=
  Nat.log_mono_right (Nat.pow_le_pow_left (Int.toNat_le_toNat h) 22)

lemma bin22_lt {v w : ℤ} (hv : 1 ≤ v) (h : 32 * v ≤ 31 * w) : bin22 v < bin22 w := by
  have hw : 1 ≤ w := by omega
  have key : 2 * v.toNat ^ 22 < w.toNat ^ 22 := by
    have h1 : (32 * v) ^ 22 ≤ (31 * w) ^ 22 := pow_le_pow_left₀ (by omega) h 22
    rw [mul_pow, mul_pow] at h1
    have h2 : (2 : ℤ) * 31 ^ 22 < 32 ^ 22 := by norm_num
    have hv22 : (0 : ℤ) < v ^ 22 := by positivity
    have h3 : (31 : ℤ) ^ 22 * (2 * v ^ 22) < 31 ^ 22 * w ^ 22 := by nlinarith
    have h4 : 2 * v ^ 22 < w ^ 22 := lt_of_mul_lt_mul_left h3 (by positivity)
    have ev' : ((v.toNat : ℤ)) = v := Int.toNat_of_nonneg (by omega)
    have ew : ((w.toNat : ℤ)) = w := Int.toNat_of_nonneg (by omega)
    have : ((2 * v.toNat ^ 22 : ℕ) : ℤ) < ((w.toNat ^ 22 : ℕ) : ℤ) := by push_cast; rw [ev', ew]; exact h4
    exact_mod_cast this
  unfold bin22
  have hv1 : 1 ≤ v.toNat := by omega
  have hpos : v.toNat ^ 22 ≠ 0 := by positivity
  have h5 := Nat.pow_log_le_self 2 hpos
  have h6 : 2 ^ (Nat.log 2 (v.toNat ^ 22) + 1) ≤ w.toNat ^ 22 := by rw [pow_succ]; omega
  have := Nat.le_log_of_pow_le (by norm_num) h6
  omega

lemma bin22_lt_Z {v : ℤ} (hv : 1 ≤ v) {Z : ℕ} (hZ : v < 2 ^ Z) : bin22 v < 22 * Z := by
  unfold bin22
  have hv1 : 1 ≤ v.toNat := by omega
  apply Nat.log_lt_of_lt_pow (by positivity)
  have ev' : ((v.toNat : ℤ)) = v := Int.toNat_of_nonneg (by omega)
  have : (v.toNat : ℤ) < ((2 ^ Z : ℕ) : ℤ) := by push_cast; rw [ev']; exact hZ
  have h1 : v.toNat < 2 ^ Z := by exact_mod_cast this
  calc v.toNat ^ 22 < (2 ^ Z) ^ 22 := Nat.pow_lt_pow_left h1 (by norm_num)
    _ = 2 ^ (22 * Z) := by rw [← pow_mul, mul_comm]

/-! ### The potential -/

/-- The step from `(E, h)` is a call. -/
def IsCall (E : Mat n) (h : Vec n) : Prop :=
  ∃ x y, choosePair E h = some (x, y) ∧ h x ≠ h y ∧ ∃ j, 2 * h j ≤ h y ∧ 0 < symA E y j

open scoped Classical in
/-- The labels at least as tall as the target, if the step is a call. -/
noncomputable def psi (E : Mat n) (h : Vec n) : ℕ :=
  match choosePair E h with
  | none => 0
  | some (_, y) => if IsCall E h then (univ.filter fun j => h y ≤ h j).card else 0

/-- **The potential of the outer loop.** -/
noncomputable def Phi (E : Mat n) (h : Vec n) : ℕ := (n + 1) * ∑ j, bin22 (h j) + psi E h

lemma psi_le (E : Mat n) (h : Vec n) : psi E h ≤ n := by
  classical
  unfold psi
  split
  · exact Nat.zero_le _
  · split_ifs
    · exact (card_le_univ _).trans (by simp)
    · exact Nat.zero_le _

lemma psi_eq {E : Mat n} {h : Vec n} {x y : Fin n} (hc : choosePair E h = some (x, y)) (hcall : IsCall E h) :
    psi E h = (univ.filter fun j => h y ≤ h j).card := by
  classical
  unfold psi; rw [hc]; simp only; rw [if_pos hcall]

lemma psi_zero {E : Mat n} {h : Vec n} (hcall : ¬ IsCall E h) : psi E h = 0 := by
  classical
  unfold psi
  split
  · rfl
  · rw [if_neg hcall]

/-- A drop at one slot, all heights nonincreasing and positive: `Phi` drops. -/
lemma Phi_drop {E E' : Mat n} {h h' : Vec n} (hpos' : ∀ j, 0 < h' j) (hle : ∀ j, h' j ≤ h j) {s : Fin n}
    (hs : 32 * h' s ≤ 31 * h s) : Phi E' h' < Phi E h := by
  unfold Phi
  have hlt : ∑ j, bin22 (h' j) < ∑ j, bin22 (h j) :=
    sum_lt_sum (fun j _ => bin22_mono (hle j)) ⟨s, mem_univ s, bin22_lt (by have := hpos' s; omega) hs⟩
  have := psi_le E' h'
  nlinarith

/-- **Lemma 8.2.** After an exhausted call on `y` (only column `y` changed, the new target pairs `≤ 0` with the
old `S`, its height is in `(31H/32, H)`), a following call has target height `≥ H`. -/
lemma lemma82 {E E' : Mat n} {h h' : Vec n} {x y : Fin n} (hc : choosePair E h = some (x, y))
    (hpos' : ∀ j, 0 < h' j) (hh' : ∀ l, l ≠ y → h' l = h l) (hbig : 31 * h y < 32 * h' y)
    (hE' : ∀ u v, u ≠ y → v ≠ y → symA E' u v = symA E u v)
    (hex : ∀ v, v ≠ y → 2 * h v ≤ h y → symA E' y v ≤ 0)
    {x₂ y₂ : Fin n} (hc₂ : choosePair E' h' = some (x₂, y₂)) (hcall : ∃ j, 2 * h' j ≤ h' y₂ ∧ 0 < symA E' y₂ j) :
    h y ≤ h' y₂ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨j, hj, hjp⟩ := hcall
  have hp₂ := hpos' y₂
  have hjy₂ : j ≠ y₂ := fun e => by rw [e] at hj; omega
  by_cases hy₂ : y₂ = y
  · subst hy₂
    have hjy : j ≠ y₂ := hjy₂
    have := hex j hjy (by rw [← hh' j hjy]; omega)
    omega
  · by_cases hjy : j = y
    · subst hjy; omega
    · rw [hE' y₂ j hy₂ hjy] at hjp
      have h1 := lower_obtuse hc (Ne.symm hjy₂) (by rw [← hh' y₂ hy₂]; exact hlt)
        (by rw [← hh' j hjy]; have := hpos' j; omega)
      omega

/-- `psi` drops after an exhausted call. -/
lemma psi_lt {E E' : Mat n} {h h' : Vec n} {x y : Fin n} (hc : choosePair E h = some (x, y)) (hcE : IsCall E h)
    (hpos' : ∀ j, 0 < h' j) (hh' : ∀ l, l ≠ y → h' l = h l) (hbig : 31 * h y < 32 * h' y) (hlt : h' y < h y)
    (hE' : ∀ u v, u ≠ y → v ≠ y → symA E' u v = symA E u v)
    (hex : ∀ v, v ≠ y → 2 * h v ≤ h y → symA E' y v ≤ 0) : psi E' h' < psi E h := by
  classical
  rw [psi_eq hc hcE]
  have hy : y ∈ univ.filter fun j => h y ≤ h j := by simp
  have hpos : 0 < (univ.filter fun j => h y ≤ h j).card := card_pos.2 ⟨y, hy⟩
  by_cases hc' : IsCall E' h'
  · obtain ⟨x₂, y₂, hc₂, hne₂, hcall⟩ := hc'
    rw [psi_eq hc₂ ⟨x₂, y₂, hc₂, hne₂, hcall⟩]
    have hH := lemma82 hc hpos' hh' hbig hE' hex hc₂ hcall
    have hsub : (univ.filter fun j => h' y₂ ≤ h' j) ⊆ (univ.filter fun j => h y ≤ h j).erase y := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and, mem_erase] at hj ⊢
      have hjy : j ≠ y := fun e => by subst e; omega
      exact ⟨hjy, by rw [← hh' j hjy]; omega⟩
    have := card_le_card hsub
    rw [card_erase_of_mem hy] at this
    omega
  · rw [psi_zero hc']; exact hpos

/-! ### One outer iteration -/

lemma vecMul_colOp (h : Vec n) (y : Fin n) (v : Vec n) (l : Fin n) :
    (h ᵥ* colOp y v) l = if l = y then h ⬝ᵥ v else h l := by
  rw [vecMul_col, col_colOp]; split_ifs <;> simp [dot_ev]

section Frame

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n}
include hU

/-- **Every outer iteration lowers the potential.** -/
theorem Phi_step {F : Fuel} (hcorr : 96 * n ^ 2 < F.corr) (hFu : FuelOK F n) {E : Mat n}
    {h : Vec n} {Mt : Mat n} (hFi : FInv U h₀ E h Mt) {M : Mat n} (hs : stepPh F E h = .next M) :
    Phi (Mᵀ * E * M) (h ᵥ* M) < Phi E h ∧ ∀ l, (h ᵥ* M) l ≤ h l := by
  have hFi' := stepPh_frame hU hFi hs
  have hpos' := hFi'.pos
  have hpos := hFi.pos
  unfold stepPh at hs
  rcases hc : choosePair E h with _ | ⟨x, y⟩ <;> rw [hc] at hs
  · simp at hs
  have hxy := choosePair_ne hc
  have hle : h x ≤ h y := by rcases (choosePair_spec hc).2.1 with h1 | h1 <;> omega
  have hxyp := (choosePair_spec hc).1
  simp only at hs
  split_ifs at hs with heq hclose h1 h2 h3
  · -- reflection at pairing 1
    simp only [SO.next.injEq] at hs; subst hs
    have hxS : ¬ 2 * h x ≤ h y := fun hx => by
      have := hclose x hx; rw [symA, Matrix.add_apply, transpose_apply] at this hxyp
      have e : symA E y x = symA E x y := by simp [symA, add_comm]
      simp only [symA, Matrix.add_apply, transpose_apply] at e; omega
    have hle' : ∀ j, (h ᵥ* colOp y (ev y - ev x)) j ≤ h j := fun j => by
      rw [vecMul_colOp]; split_ifs with hj
      · subst hj; simp [dotProduct_sub, dot_ev]; have := hpos x; omega
      · exact le_rfl
    refine ⟨Phi_drop hpos' hle' (s := y) ?_, hle'⟩
    rw [vecMul_colOp, if_pos rfl]; simp [dotProduct_sub, dot_ev]; omega
  · -- pair division
    simp only [SO.next.injEq] at hs; subst hs
    have hxS : ¬ 2 * h x ≤ h y := fun hx => by
      have := hclose x hx
      have e : symA E y x = symA E x y := by simp [symA, add_comm]
      omega
    have ht : 0 < h y - h x := by omega
    set j := h x / (h y - h x) with hj
    have hlo : j * (h y - h x) ≤ h x := Int.ediv_mul_le _ ht.ne'
    have hhi : h x < (j + 1) * (h y - h x) := by
      have := Int.lt_ediv_add_one_mul_self (h x) ht; rw [← hj] at this; linarith
    have hval : ∀ s, (h ᵥ* pdivMat x y j) s =
        if s = x then h x - j * (h y - h x) else if s = y then (j + 1) * (h y - h x) - h x else h s := by
      intro s
      rw [vecMul_col, col_pdiv x y hxy]
      split_ifs
      · rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dot_ev, dot_ev]; ring
      · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dot_ev, dot_ev]; ring
      · rw [dot_ev]
    have hj0 : 0 ≤ j := Int.ediv_nonneg (hpos x).le ht.le
    have hle' : ∀ s, (h ᵥ* pdivMat x y j) s ≤ h s := fun s => by
      rw [hval]; split_ifs with h1 h2
      · subst h1; have := mul_nonneg hj0 ht.le; linarith
      · subst h2; linarith
      · exact le_rfl
    refine ⟨Phi_drop hpos' hle' (s := y) ?_, hle'⟩
    rw [hval, if_neg (Ne.symm hxy), if_pos rfl]; linarith
  · -- a call
    split at hs
    · rename_i W ε hcl
      simp only [SO.next.injEq] at hs; subst hs
      set c : Ctx n := ⟨E, h, y⟩ with hcdef
      have hcO : CtxOK c := ctxOK_of_frame hU (c := c) hFi hc
      have hE := elemT_tp hU (c := c) hFi hc hcorr
      push Not at hclose
      obtain ⟨j₀, hj₀S, hj₀p⟩ := hclose
      have hcall : ∃ j, c.inS j ∧ 0 < c.p 0 j := ⟨j₀, hj₀S, by simpa [Ctx.p, Ctx.G] using hj₀p⟩
      obtain ⟨hW0, hWS, hq⟩ := callLoop_qc hcO hE hFu F.phases 0 W ε (tp_start hcO hcall) hcl
      have hWy : W y = 0 := by
        by_contra hne; exact inS_ne_y hcO (hWS y hne) rfl
      have hhv : h ⬝ᵥ (ev y - W) = c.ht W := by rw [dotProduct_sub, dot_ev]; rfl
      have hnew : ∀ l, (h ᵥ* colOp y (ε • (ev y - W))) l = if l = y then ε * c.ht W else h l := by
        intro l; rw [vecMul_colOp, dotProduct_smul, hhv, smul_eq_mul]
      have hH : c.H = h y := rfl
      rcases hq with ⟨rfl, hneg, hflip⟩ | ⟨rfl, hpos1, hdrop⟩ | ⟨rfl, hbig, hlt, hex⟩
      · have hle' : ∀ l, (h ᵥ* colOp y ((-1 : ℤ) • (ev y - W))) l ≤ h l := fun l => by
          rw [hnew]; split_ifs with hl
          · subst hl; rw [← hH]; omega
          · exact le_rfl
        refine ⟨Phi_drop hpos' hle' (s := y) ?_, hle'⟩
        rw [hnew, if_pos rfl, ← hH]; omega
      · have hle' : ∀ l, (h ᵥ* colOp y ((1 : ℤ) • (ev y - W))) l ≤ h l := fun l => by
          rw [hnew]; split_ifs with hl
          · subst hl; rw [← hH]; omega
          · exact le_rfl
        refine ⟨Phi_drop hpos' hle' (s := y) ?_, hle'⟩
        rw [hnew, if_pos rfl, ← hH]; omega
      · -- exhausted: Lemma 8.2
        have hle' : ∀ l, (h ᵥ* colOp y ((1 : ℤ) • (ev y - W))) l ≤ h l := fun l => by
          rw [hnew]; split_ifs with hl
          · subst hl; rw [← hH]; omega
          · exact le_rfl
        have hB : ∑ j, bin22 ((h ᵥ* colOp y ((1 : ℤ) • (ev y - W))) j) ≤ ∑ j, bin22 (h j) :=
          sum_le_sum fun j _ => bin22_mono (hle' j)
        have hcE : IsCall E h := ⟨x, y, hc, heq, j₀, hj₀S, hj₀p⟩
        have hcol : ∀ l, col (colOp y ((1 : ℤ) • (ev y - W))) l = if l = y then ev y - W else ev l := by
          intro l; rw [col_colOp, one_smul]
        have hpsi := psi_lt (E' := (colOp y ((1 : ℤ) • (ev y - W)))ᵀ * E * colOp y ((1 : ℤ) • (ev y - W)))
          hc hcE hpos' (fun l hl => by rw [hnew, if_neg hl]) (by rw [hnew, if_pos rfl, ← hH]; omega)
          (by rw [hnew, if_pos rfl, ← hH]; omega)
          (fun u v hu hv => by rw [symA_congr, hcol, hcol, if_neg hu, if_neg hv, pr_ev_ev])
          (fun v hv hvS => by
            rw [symA_congr, hcol, hcol, if_pos rfl, if_neg hv, ← p_eq_pr hU (c := c) hFi]
            exact hex v hvS)
        refine ⟨?_, hle'⟩
        unfold Phi
        nlinarith
    · exact absurd hs (by simp)
    · exact absurd hs (by simp)

end Frame

/-! ### Fuels and termination -/

/-- The inner fuels of PHASE: phases per call, growth increments, PD firings, corrections, enlargements. -/
def phaseFuel (n Z : ℕ) : Fuel :=
  ⟨9241 * n * Z + 231 * (Z + 8) + 1, 6 * n + 1, 4 * n ^ 2 + 1, 96 * n ^ 2 + 1, n + 1⟩

/-- The outer fuel (frame writes). -/
def outerFuel (n Z : ℕ) : ℕ := 22 * n * (n + 1) * Z + n + 1

/-- Sufficient fuels. -/
structure PhaseFuelOK (F : Fuel) (n Z : ℕ) : Prop where
  fuel : FuelOK F n
  corr : 96 * n ^ 2 < F.corr
  phases : 9241 * n * Z + 231 * (Z + 8) < F.phases

lemma phaseFuel_ok (n Z : ℕ) : PhaseFuelOK (phaseFuel n Z) n Z :=
  ⟨⟨by simp [phaseFuel], by simp [phaseFuel], by simp [phaseFuel]⟩, by simp [phaseFuel], by simp [phaseFuel]⟩

section Term

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n}
include hU

lemma stepPh_ne_oof {F : Fuel} {Z : ℕ} (hF : PhaseFuelOK F n Z) {E : Mat n} {h : Vec n} {Mt : Mat n}
    (hFi : FInv U h₀ E h Mt) (hZ : ∀ j, h j < 2 ^ Z) : stepPh F E h ≠ .oof := by
  unfold stepPh
  rcases hc : choosePair E h with _ | ⟨x, y⟩
  · simp
  simp only
  split_ifs with heq hclose
  all_goals try (simp; done)
  set c : Ctx n := ⟨E, h, y⟩ with hcdef
  have hcO : CtxOK c := ctxOK_of_frame hU (c := c) hFi hc
  have hE := elemT_tp hU (c := c) hFi hc hF.corr
  push Not at hclose
  obtain ⟨j₀, hj₀S, hj₀p⟩ := hclose
  have hcall : ∃ j, c.inS j ∧ 0 < c.p 0 j := ⟨j₀, hj₀S, by simpa [Ctx.p, Ctx.G] using hj₀p⟩
  have hne := callLoop_ne_oof hcO hE hF.fuel (hZ y) hcall hF.phases
  split
  · simp
  · simp
  · rename_i hoof; exact absurd hoof hne

lemma loopPh_ne_oof {F : Fuel} {Z : ℕ} (hF : PhaseFuelOK F n Z) :
    ∀ (fuel : ℕ) (E : Mat n) (h : Vec n) (Mt : Mat n), FInv U h₀ E h Mt → (∀ j, h j < 2 ^ Z) →
      Phi E h < fuel → loopPh F fuel E h ≠ .outOfFuel
  | 0, _, _, _, _, _, hf => absurd hf (Nat.not_lt_zero _)
  | f + 1, E, h, Mt, hFi, hZ, hf => by
    simp only [loopPh]
    rcases hs : stepPh F E h with _ | _ | M | _
    · simp
    · simp
    · obtain ⟨hlt, hle⟩ := Phi_step hU hF.corr hF.fuel hFi hs
      exact loopPh_ne_oof hF f _ _ _ (stepPh_frame hU hFi hs) (fun j => lt_of_le_of_lt (hle j) (hZ j))
        (by omega)
    · exact absurd hs (stepPh_ne_oof hU hF hFi hZ)

/-- **Termination of PHASE with explicit polynomial fuels** (`PHASE-PROOF.md` §0.3 item 1, §10). For `U` with
unit diagonal and heights `|h₀ j| < 2^Z`: with inner fuels satisfying `PhaseFuelOK F n Z` (phases per call
`> 9241·n·Z + 231·(Z + 8)`, growth `> 6n`, PD sort `> 4n²`, corrections `> 96n²`, enlargements `> n`;
e.g. `phaseFuel n Z`) and outer fuel `> 22·n·(n + 1)·Z + n`, PHASE never runs out of fuel. -/
theorem descendPh_terminates {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z) {F : Fuel} (hF : PhaseFuelOK F n Z)
    {fuel : ℕ} (hfuel : 22 * n * (n + 1) * Z + n < fuel) : descendPh F U h₀ fuel ≠ .outOfFuel := by
  unfold descendPh
  split_ifs with hz
  · simp
  · have h0 : ∀ j, h₀ j ≠ 0 := by
      intro j hj
      apply hz
      simp only [List.any_eq_true, List.mem_finRange, decide_eq_true_eq, true_and]
      exact ⟨j, hj⟩
    have hFi := finv_init hU h0
    have hval : ∀ j, (h₀ ᵥ* signMat h₀) j = |h₀ j| := fun j => by
      simp only [signMat, vecMul_diagonal]
      split_ifs with hj
      · rw [abs_of_neg hj]; ring
      · rw [abs_of_nonneg (not_lt.1 hj)]; ring
    refine loopPh_ne_oof hU hF fuel _ _ _ hFi (fun j => by rw [hval]; exact hZ j) ?_
    have hb : ∀ j, bin22 ((h₀ ᵥ* signMat h₀) j) ≤ 22 * Z := fun j => by
      have := bin22_lt_Z (hFi.pos j) (by rw [hval]; exact hZ j)
      omega
    have hsum : ∑ j, bin22 ((h₀ ᵥ* signMat h₀) j) ≤ n * (22 * Z) := by
      calc ∑ j, bin22 ((h₀ ᵥ* signMat h₀) j) ≤ ∑ _j : Fin n, 22 * Z := sum_le_sum fun j _ => hb j
        _ = n * (22 * Z) := by simp
    have hpsi := psi_le ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀)
    unfold Phi
    have : (n + 1) * ∑ j, bin22 ((h₀ ᵥ* signMat h₀) j) ≤ (n + 1) * (n * (22 * Z)) :=
      Nat.mul_le_mul_left _ hsum
    nlinarith

end Term

/-- With the explicit fuels, PHASE never runs out of fuel. -/
theorem descendPh_phaseFuel {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z) :
    descendPh (phaseFuel n Z) U h₀ (outerFuel n Z) ≠ .outOfFuel :=
  descendPh_terminates hU hZ (phaseFuel_ok n Z) (by unfold outerFuel; omega)

/-- **The total number of phases is `O(n³Z²)`**: (frame writes) × (phases per call) `≤ 520766·n³·Z²`. -/
theorem phase_total_le {Z : ℕ} (hn : 1 ≤ n) (hZ : 1 ≤ Z) :
    outerFuel n Z * (phaseFuel n Z).phases ≤ 520766 * n ^ 3 * Z ^ 2 := by
  unfold outerFuel phaseFuel
  simp only
  have a : 1 * 1 ≤ n * Z := Nat.mul_le_mul hn hZ
  have b : n ≤ n ^ 2 := by nlinarith
  have c : n * Z ≤ n ^ 2 * Z := Nat.mul_le_mul_right _ b
  have d : Z ≤ n * Z := Nat.le_mul_of_pos_left _ hn
  have e1 : 22 * n * (n + 1) * Z = 22 * (n ^ 2 * Z) + 22 * (n * Z) := by ring
  have e2 : 46 * n ^ 2 * Z = 46 * (n ^ 2 * Z) := by ring
  have e3 : 11321 * n * Z = 11321 * (n * Z) := by ring
  have e4 : 9241 * n * Z = 9241 * (n * Z) := by ring
  have h1 : 22 * n * (n + 1) * Z + n + 1 ≤ 46 * n ^ 2 * Z := by
    rw [e1, e2]
    have : n ≤ n ^ 2 * Z := le_trans b (Nat.le_mul_of_pos_right _ hZ)
    omega
  have h2 : 9241 * n * Z + 231 * (Z + 8) + 1 ≤ 11321 * n * Z := by
    rw [e3, e4]; omega
  calc (22 * n * (n + 1) * Z + n + 1) * (9241 * n * Z + 231 * (Z + 8) + 1)
      ≤ (46 * n ^ 2 * Z) * (11321 * n * Z) := Nat.mul_le_mul h1 h2
    _ = 520766 * n ^ 3 * Z ^ 2 := by ring

end QuiverMutation.SimpleDesc.Phase
