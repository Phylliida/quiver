import QuiverMutation.SimpleDesc.EvictCall
import QuiverMutation.SimpleDesc.PhaseOuter

/-!
# LEVICT: Theorem LEVICT items 1–2 (`LEVICT-PROOF.md` §0.3, §4)

The outer iteration of LEVICT is PHASE's with the eviction call (`stepEv`). `stepEv_eq`: away from calls it *is*
PHASE's step (for any PHASE fuel), so the close-pair cases of PHASE's frame invariant (`stepPh_frame`), potential
(`Phi_step`, Lemma 8.2) and no-rejection proof (`stepPh_ne_reject`) apply verbatim; a call ends with PHASE's
end predicates `SQ` and `QC` (`evCall_spec`), which is all those proofs use of a call ((CA1)–(CA5)).

* `descendEv_sound` (item 1, soundness): as `descendPh_sound`, for every input and all fuels.
* `descendEv_valid` (item 2): on valid inputs LEVICT never rejects and returns `Π` up to order.
* `descendEv_terminates` (item 1, termination): with `EvFuelOK F n Z` (growth `> 6n`, PD `> 4n²`, corrections
  `> 96n²`, events per admission `> n`, admissions per call `≥ 2^Z`) and outer fuel `> 22n(n+1)Z + n`, LEVICT never
  runs out of fuel when `|h₀ j| < 2^Z`; at most `22n(n+1)Z + n` frame writes (`Phi` as in PHASE).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase

variable {n : ℕ}

/-- Away from calls, a LEVICT step is a PHASE step (for any PHASE fuel). -/
lemma stepEv_eq (F : EvFuel) (F' : Fuel) (E : Mat n) (h : Vec n) :
    stepEv F E h = stepPh F' E h ∨
    ∃ x y, choosePair E h = some (x, y) ∧ h x ≠ h y ∧
      ¬ (∀ j, (⟨E, h, y⟩ : Ctx n).inS j → symA E y j ≤ 0) ∧
      stepEv F E h = callSO y (evCall ⟨E, h, y⟩ F) := by
  unfold stepEv stepPh
  rcases hc : choosePair E h with _ | ⟨x, y⟩
  · left; rfl
  · simp only
    by_cases heq : h x = h y
    · left; simp [heq]
    · by_cases hcl : ∀ j, (⟨E, h, y⟩ : Ctx n).inS j → symA E y j ≤ 0
      · left; simp only [if_neg heq, if_pos hcl]
      · right; exact ⟨x, y, rfl, heq, hcl, by simp only [if_neg heq, if_neg hcl]⟩

lemma call_pos {E : Mat n} {h : Vec n} {y : Fin n} (hcl : ¬ ∀ j, (⟨E, h, y⟩ : Ctx n).inS j → symA E y j ≤ 0) :
    ∃ j, (⟨E, h, y⟩ : Ctx n).inS j ∧ 0 < (⟨E, h, y⟩ : Ctx n).p 0 j := by
  push Not at hcl
  obtain ⟨j₀, hj₀S, hj₀p⟩ := hcl
  exact ⟨j₀, hj₀S, by simpa [Ctx.p, Ctx.G] using hj₀p⟩

section Frame

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n}
include hU

/-- **One outer iteration preserves the frame invariant.** -/
lemma stepEv_frame {F : EvFuel} {E : Mat n} {h : Vec n} {Mt : Mat n} (hF : FInv U h₀ E h Mt) {M : Mat n}
    (hs : stepEv F E h = .next M) : FInv U h₀ (Mᵀ * E * M) (h ᵥ* M) (Mt * M) := by
  rcases stepEv_eq F (phaseFuel n 0) E h with he | ⟨x, y, hc, -, hcl, he⟩
  · rw [he] at hs; exact stepPh_frame hU hF hs
  · rw [he] at hs
    unfold callSO at hs
    split at hs
    · rename_i W ε hcall
      simp only [SO.next.injEq] at hs; subst hs
      obtain ⟨⟨P, hP, hv⟩, hε, hpos⟩ :=
        ((evCall_spec hU (c := ⟨E, h, y⟩) hF hc F (call_pos hcl)).1 W ε hcall).1
      refine frame_colOp hU hF hP hε ?_ ?_
      · rw [mulVec_smul, hv]
      · rw [dotProduct_smul, smul_eq_mul]
        have : h ⬝ᵥ (ev y - W) = Ctx.ht ⟨E, h, y⟩ W := by simp [Ctx.ht, dotProduct_sub, ev]
        rw [this]; exact hpos
    · exact absurd hs (by simp)
    · exact absurd hs (by simp)

lemma loopEv_frame {F : EvFuel} :
    ∀ (fuel : ℕ) (E : Mat n) (h : Vec n) (Mt : Mat n), FInv U h₀ E h Mt →
      ∀ {E' : Mat n} {h' : Vec n}, loopEv F fuel E h = .ok E' h' →
        ∃ Mt', FInv U h₀ E' h' Mt' ∧ choosePair E' h' = none
  | 0, E, h, Mt, _, E', h', hl => by simp [loopEv] at hl
  | f + 1, E, h, Mt, hF, E', h', hl => by
    simp only [loopEv] at hl
    rcases hs : stepEv F E h with _ | _ | M | _ <;> rw [hs] at hl
    · simp only [Res.ok.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      refine ⟨Mt, hF, ?_⟩
      unfold stepEv at hs
      rcases hc : choosePair E h with _ | ⟨x, y⟩
      · rfl
      · rw [hc] at hs; simp only at hs
        split_ifs at hs <;> (try unfold callSO at hs) <;> (try split at hs) <;> simp at hs
    · simp at hl
    · exact loopEv_frame f _ _ _ (stepEv_frame hU hF hs) hl
    · simp at hl

omit hU in
/-- **LEVICT soundness** (`LEVICT-PROOF.md` Theorem LEVICT item 1; same conclusion as `Phase.descendPh_sound`).
For `U` with unit diagonal, any height row `h₀` and all fuels: if LEVICT returns `(E, h)`, then all heights are
positive, `A = E + Eᵀ` has diagonal `2` and nonpositive off-diagonal entries, and `E = M_totᵀ U M_tot`,
`h = h₀ M_tot` for a unimodular `M_tot` whose columns are real roots of `S = U + Uᵀ`, generate the Weyl group of
`S`, and have every unit vector `e_k` as `±w b_l` with `w` in the group of the columns. -/
theorem descendEv_sound (hU : ∀ i, U i i = 1) {F : EvFuel} {fuel : ℕ} {E : Mat n} {h : Vec n}
    (hd : descendEv F U h₀ fuel = .ok E h) :
    (∀ j, 0 < h j) ∧ (∀ j, symA E j j = 2) ∧ (∀ i j, i ≠ j → symA E i j ≤ 0) ∧
    ∃ Mt : Mat n, (Mt.det = 1 ∨ Mt.det = -1) ∧ E = Mtᵀ * U * Mt ∧ h = h₀ ᵥ* Mt ∧
      (∀ j, IsRealRoot (U + Uᵀ) (col Mt j)) ∧
      (∀ W, IsWgen (U + Uᵀ) (col Mt) W ↔ IsW (U + Uᵀ) W) ∧
      (∀ k, ∃ (W : Mat n) (l : Fin n) (ε : ℤ), IsWgen (U + Uᵀ) (col Mt) W ∧ (ε = 1 ∨ ε = -1) ∧
        simple k = ε • (W *ᵥ col Mt l)) := by
  unfold descendEv at hd
  split_ifs at hd with hz
  have h0 : ∀ j, h₀ j ≠ 0 := by
    intro j hj
    apply hz
    simp only [List.any_eq_true, List.mem_finRange, decide_eq_true_eq, true_and]
    exact ⟨j, hj⟩
  obtain ⟨Mt, hF, hnone⟩ := loopEv_frame hU fuel _ _ _ (finv_init hU h0) hd
  have hS := isCartanLike_sym hU
  refine ⟨hF.pos, fun j => symA_diag (hF.unitDiag hU) j, choosePair_none hnone,
    Mt, det_of_moveInv hF.mv, hF.hE, hF.hh, hF.mv.root, fun W => MoveInv.isWgen_iff hS hF.mv,
    hF.mv.simple_eq⟩

/-- **Every outer iteration lowers PHASE's potential** (`PHASE-PROOF.md` Lemmas 8.1–8.2 via (CA4)). -/
theorem Phi_stepEv {F : EvFuel} {E : Mat n} {h : Vec n} {Mt : Mat n} (hFi : FInv U h₀ E h Mt) {M : Mat n}
    (hs : stepEv F E h = .next M) :
    Phi (Mᵀ * E * M) (h ᵥ* M) < Phi E h ∧ ∀ l, (h ᵥ* M) l ≤ h l := by
  rcases stepEv_eq F (phaseFuel n 0) E h with he | ⟨x, y, hc, heq, hclose, he⟩
  · rw [he] at hs
    exact Phi_step hU (phaseFuel_ok n 0).corr (phaseFuel_ok n 0).fuel hFi hs
  · have hFi' := stepEv_frame hU hFi hs
    have hpos' := hFi'.pos
    rw [he] at hs
    unfold callSO at hs
    split at hs
    · rename_i W ε hcl
      simp only [SO.next.injEq] at hs; subst hs
      set c : Ctx n := ⟨E, h, y⟩ with hcdef
      have hcall := call_pos hclose
      obtain ⟨hW0, hWS, hq⟩ := ((evCall_spec hU (c := c) hFi hc F hcall).1 W ε hcl).2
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
        push Not at hclose
        obtain ⟨j₀, hj₀S, hj₀p⟩ := hclose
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

/-! ### Valid inputs -/

section Valid

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {P : Mat n} (hV : Valid U h₀ P)
include hU hV

/-- **One outer iteration never rejects** on a valid frame. -/
lemma stepEv_ne_reject {F : EvFuel} {E : Mat n} {h : Vec n} {Mt : Mat n} (hF : FInv U h₀ E h Mt) :
    stepEv F E h ≠ .reject := by
  rcases stepEv_eq F (phaseFuel n 0) E h with he | ⟨x, y, hc, -, hcl, he⟩
  · rw [he]; exact stepPh_ne_reject hU hV hF
  · rw [he]
    unfold callSO
    split
    · simp
    · rename_i hrej
      exact absurd ⟨P, hV⟩ ((evCall_spec hU (c := ⟨E, h, y⟩) hF hc F (call_pos hcl)).2.1 hrej)
    · simp

lemma loopEv_ne_rejected {F : EvFuel} :
    ∀ (fuel : ℕ) (E : Mat n) (h : Vec n) (Mt : Mat n), FInv U h₀ E h Mt → loopEv F fuel E h ≠ .rejected
  | 0, E, h, Mt, _ => by simp [loopEv]
  | f + 1, E, h, Mt, hF => by
    simp only [loopEv]
    rcases hs : stepEv F E h with _ | _ | M | _
    · simp
    · exact absurd hs (stepEv_ne_reject hU hV hF)
    · exact loopEv_ne_rejected f _ _ _ (stepEv_frame hU hF hs)
    · simp

omit hV in
omit hU in
/-- **LEVICT on valid inputs** (`LEVICT-PROOF.md` Theorem LEVICT item 2; as `Phase.descendPh_valid`): for a valid
input (SDESC's `Valid`: a generating real-root frame with simple system `Π = (col P)` on which `h₀` is positive),
LEVICT never rejects (for any fuels), and a returned frame is `Π` up to order. -/
theorem descendEv_valid (hU : ∀ i, U i i = 1) (hV : Valid U h₀ P) (F : EvFuel) (fuel : ℕ) :
    descendEv F U h₀ fuel ≠ .rejected ∧
      ∀ E h, descendEv F U h₀ fuel = .ok E h → ∃ (Mt : Mat n) (σ : Equiv.Perm (Fin n)),
        E = Mtᵀ * U * Mt ∧ h = h₀ ᵥ* Mt ∧ ∀ j, col Mt j = col P (σ j) := by
  have h0 : ∀ j, h₀ j ≠ 0 := by
    intro j
    have := hV.height_ne hU (IsRealRoot.simple (S := U + Uᵀ) j)
    rwa [show h₀ ⬝ᵥ simple j = h₀ j by simp [simple]] at this
  have hz : ¬ ((List.finRange n).any fun j => decide (h₀ j = 0)) = true := by
    simp only [List.any_eq_true, List.mem_finRange, decide_eq_true_eq, true_and, not_exists]
    exact h0
  refine ⟨?_, fun E h hd => ?_⟩
  · unfold descendEv
    rw [if_neg hz]
    exact loopEv_ne_rejected hU hV fuel _ _ _ (finv_init hU h0)
  · unfold descendEv at hd
    rw [if_neg hz] at hd
    obtain ⟨Mt, hF, hnone⟩ := loopEv_frame hU fuel _ _ _ (finv_init hU h0) hd
    obtain ⟨σ, hσ⟩ := output_simple hU hV hF hnone
    exact ⟨Mt, σ, hF.hE, hF.hh, hσ⟩

end Valid

/-! ### Fuels and termination -/

/-- Sufficient fuels of LEVICT. -/
structure EvFuelOK (F : EvFuel) (n Z : ℕ) : Prop where
  grow : 6 * n < F.grow
  pd : 4 * n ^ 2 < F.pd
  corr : 96 * n ^ 2 < F.corr
  prune : n < F.prune
  adm : 2 ^ Z ≤ F.adm

/-- The explicit inner fuels of LEVICT (admissions per call `2^Z`: every admission lowers the signed target
height by at least one, Lemma 3.6; the polynomial event count is item 3, not used here). -/
def evFuel (n Z : ℕ) : EvFuel :=
  { grow := 6 * n + 1, pd := 4 * n ^ 2 + 1, corr := 96 * n ^ 2 + 1, adm := 2 ^ Z, prune := n + 1 }

lemma evFuel_ok (n Z : ℕ) : EvFuelOK (evFuel n Z) n Z :=
  ⟨by simp [evFuel], by simp [evFuel], by simp [evFuel], by simp [evFuel], by simp [evFuel]⟩

section Term

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n}
include hU

lemma stepEv_ne_oof {F : EvFuel} {Z : ℕ} (hF : EvFuelOK F n Z) {E : Mat n} {h : Vec n} {Mt : Mat n}
    (hFi : FInv U h₀ E h Mt) (hZ : ∀ j, h j < 2 ^ Z) : stepEv F E h ≠ .oof := by
  rcases stepEv_eq F (phaseFuel n Z) E h with he | ⟨x, y, hc, -, hcl, he⟩
  · rw [he]; exact stepPh_ne_oof hU (phaseFuel_ok n Z) hFi hZ
  · rw [he]
    unfold callSO
    split
    · simp
    · simp
    · rename_i hoof
      refine absurd hoof ((evCall_spec hU (c := ⟨E, h, y⟩) hFi hc F (call_pos hcl)).2.2
        ⟨hF.grow, hF.pd, hF.corr, hF.prune⟩ ?_)
      exact lt_of_lt_of_le (hZ y) (by exact_mod_cast hF.adm)

lemma loopEv_ne_oof {F : EvFuel} {Z : ℕ} (hF : EvFuelOK F n Z) :
    ∀ (fuel : ℕ) (E : Mat n) (h : Vec n) (Mt : Mat n), FInv U h₀ E h Mt → (∀ j, h j < 2 ^ Z) →
      Phi E h < fuel → loopEv F fuel E h ≠ .outOfFuel
  | 0, _, _, _, _, _, hf => absurd hf (Nat.not_lt_zero _)
  | f + 1, E, h, Mt, hFi, hZ, hf => by
    simp only [loopEv]
    rcases hs : stepEv F E h with _ | _ | M | _
    · simp
    · simp
    · obtain ⟨hlt, hle⟩ := Phi_stepEv hU hFi hs
      exact loopEv_ne_oof hF f _ _ _ (stepEv_frame hU hFi hs) (fun j => lt_of_le_of_lt (hle j) (hZ j))
        (by omega)
    · exact absurd hs (stepEv_ne_oof hU hF hFi hZ)

/-- **Termination of LEVICT with explicit fuels** (`LEVICT-PROOF.md` Theorem LEVICT item 1). For `U` with unit
diagonal and heights `|h₀ j| < 2^Z`: with inner fuels `EvFuelOK F n Z` (growth `> 6n`, PD sort `> 4n²`,
corrections `> 96n²`, events per admission `> n`, admissions per call `≥ 2^Z`; e.g. `evFuel n Z`) and outer fuel
`> 22·n·(n + 1)·Z + n` (frame writes), LEVICT never runs out of fuel. -/
theorem descendEv_terminates {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z) {F : EvFuel} (hF : EvFuelOK F n Z)
    {fuel : ℕ} (hfuel : 22 * n * (n + 1) * Z + n < fuel) : descendEv F U h₀ fuel ≠ .outOfFuel := by
  unfold descendEv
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
    refine loopEv_ne_oof hU hF fuel _ _ _ hFi (fun j => by rw [hval]; exact hZ j) ?_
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

/-- With the explicit fuels, LEVICT never runs out of fuel. -/
theorem descendEv_evFuel {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z) :
    descendEv (evFuel n Z) U h₀ (outerFuel n Z) ≠ .outOfFuel :=
  descendEv_terminates hU hZ (evFuel_ok n Z) (by unfold outerFuel; omega)

end QuiverMutation.SimpleDesc.Evict
