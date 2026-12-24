import QuiverMutation.SimpleDesc.PhaseBitsCall
import QuiverMutation.SimpleDesc.EvictOuter
import QuiverMutation.SimpleDesc.EvictCostWOuter

/-!
# LEVICT bit sizes, part 1: the outer loop (`LEVICT-PROOF.md` §8.2 "Bit lengths"; `PHASE-PROOF.md` §11)

The outer iteration of LEVICT is PHASE's with the eviction call (`stepEv`), so the outer bit-size argument of
`PhaseBitsOuter.lean` applies verbatim: a committed call ends with PHASE's end predicate `QC` (`evCall_spec`), so
its written column `ε(e_y − W)` has `ℓ₁` norm `1 + ‖W‖₁ ≤ 1 + 3H/2`. The reachable states of the outer loop of
`descendEv F U h₀` are described by `ReachEv F U h₀ τ E h` (`τ` = number of frame writes so far). For `U` with unit
diagonal, `|U i j| ≤ s`, `|h₀ j| < 2^Z` and **every** inner fuel record `F` (no fuel condition is needed: the
frame invariant, the potential `Phi` and the call end predicate hold for all fuels):

* `ReachEv.bounds`: heights in `[1, 2^Z)`, `|E a b| ≤ s · 4^((Z+1)τ)`, `τ + Phi E h ≤ 22·n·(n+1)·Z + n`;
* `ReachEv.tau_le`: `τ ≤ 22·n·(n+1)·Z + n`; `ReachEv.E_le`; `ReachEv.ctxK` (PBITS' size parameter `K`);
* `stepEv_colN`, `stepEv_bounds`: column norms `≤ 2^(Z+1)` of every frame write, entries of `M`, `Mᵀ E`, `Mᵀ E M`;
* `descendEv_reach`: a returned state is reachable; `loopEvL3_reach`, `descendEvWK_reach`: the budgeted rule
  (`descendEvWK`, `EvictCostWOuter.lean`) visits only states reachable by `descendEvW` (`ReachEv F.work`), and its
  calls (`evLoopL3`) end only as the unbudgeted calls do (`evLoopL3_ok`, `stepEvL3_next` of `EvictCostWOuter`).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase

variable {n : ℕ}

section Step

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n}
include hU

/-- **Column norms of a LEVICT frame write** are `≤ 2^(Z+1)` (any fuels). -/
theorem stepEv_colN (F : EvFuel) {Z : ℕ} {E : Mat n} {h : Vec n} {Mt : Mat n}
    (hFi : FInv U h₀ E h Mt) (hZ : ∀ j, h j < 2 ^ Z) {M : Mat n} (hs : stepEv F E h = .next M) (a : Fin n) :
    colN M a ≤ 2 ^ (Z + 1) := by
  rcases stepEv_eq F (phaseFuel n Z) E h with he | ⟨x, y, hc, -, hcl, he⟩
  · rw [he] at hs; exact stepPh_colN hU (phaseFuel_ok n Z) hFi hZ hs a
  · rw [he] at hs
    unfold callSO at hs
    split at hs
    · rename_i W ε hcall
      simp only [SO.next.injEq] at hs; subst hs
      set c : Ctx n := ⟨E, h, y⟩ with hcdef
      have hcO : CtxOK c := ctxOK_of_frame hU (c := c) hFi hc
      have hq := ((evCall_spec hU (c := c) hFi hc F (call_pos hcl)).1 W ε hcall).2
      have hsum := hq.two_sum_le hcO
      have hcall' := sum_abs_call y W hq.eps
      have hH : c.H = h y := rfl
      have := hZ y
      have h2 : (2 : ℤ) ^ (Z + 1) = 2 * 2 ^ Z := by rw [pow_succ]; ring
      have hP1 : (1 : ℤ) ≤ 2 ^ Z := one_le_pow₀ (by norm_num)
      rw [colN_colOp]
      split_ifs
      · omega
      · omega
    · exact absurd hs (by simp)
    · exact absurd hs (by simp)

/-- **One LEVICT frame write**: entries of `M`, `Mᵀ E` and `Mᵀ E M`, and the new heights. -/
theorem stepEv_bounds (F : EvFuel) {Z : ℕ} {E : Mat n} {h : Vec n} {Mt : Mat n}
    (hFi : FInv U h₀ E h Mt) (hZ : ∀ j, h j < 2 ^ Z) {B : ℤ} (hB : ∀ a b, |E a b| ≤ B) {M : Mat n}
    (hs : stepEv F E h = .next M) :
    (∀ k a, |M k a| ≤ 2 ^ (Z + 1)) ∧ (∀ a b, |(Mᵀ * E) a b| ≤ 2 ^ (Z + 1) * B) ∧
      (∀ a b, |(Mᵀ * E * M) a b| ≤ 4 ^ (Z + 1) * B) ∧ (∀ j, 0 < (h ᵥ* M) j ∧ (h ᵥ* M) j ≤ h j) := by
  have hK := stepEv_colN hU F hFi hZ hs
  refine ⟨fun k a => le_trans (abs_entry_le_colN M k a) (hK a), abs_mulT_le hB hK, fun a b => ?_, fun j => ?_⟩
  · have := abs_congr_le hB hK a b
    have e : (2 : ℤ) ^ (Z + 1) * 2 ^ (Z + 1) = 4 ^ (Z + 1) := by rw [← mul_pow]; norm_num
    rwa [e] at this
  · exact ⟨(stepEv_frame hU hFi hs).pos j, (Phi_stepEv hU hFi hs).2 j⟩

end Step

/-! ### Reachable states of the outer loop -/

/-- The states of the outer loop of `descendEv F U h₀` after `τ` frame writes. -/
inductive ReachEv (F : EvFuel) (U : Mat n) (h₀ : Vec n) : ℕ → Mat n → Vec n → Prop
  | start : (∀ j, h₀ j ≠ 0) → ReachEv F U h₀ 0 ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀)
  | step {τ : ℕ} {E : Mat n} {h : Vec n} {M : Mat n} : ReachEv F U h₀ τ E h → stepEv F E h = .next M →
      ReachEv F U h₀ (τ + 1) (Mᵀ * E * M) (h ᵥ* M)

/-- The loop only visits reachable states: a returned state is reachable. -/
lemma loopEv_reach {F : EvFuel} {U : Mat n} {h₀ : Vec n} :
    ∀ (fuel τ : ℕ) (E : Mat n) (h : Vec n) {E' : Mat n} {h' : Vec n}, ReachEv F U h₀ τ E h →
      loopEv F fuel E h = .ok E' h' → ∃ τ', ReachEv F U h₀ τ' E' h' ∧ stepEv F E' h' = .done
  | 0, _, _, _, _, _, _, hl => by simp [loopEv] at hl
  | f + 1, τ, E, h, E', h', hR, hl => by
    simp only [loopEv] at hl
    rcases hs : stepEv F E h with _ | _ | M | _ <;> rw [hs] at hl
    · simp only [Res.ok.injEq] at hl; obtain ⟨rfl, rfl⟩ := hl; exact ⟨τ, hR, hs⟩
    · simp at hl
    · exact loopEv_reach f (τ + 1) _ _ (hR.step hs) hl
    · simp at hl

/-- A returned output of `descendEv` is a reachable state. -/
lemma descendEv_reach {F : EvFuel} {U : Mat n} {h₀ : Vec n} {fuel : ℕ} {E : Mat n} {h : Vec n}
    (hd : descendEv F U h₀ fuel = .ok E h) : ∃ τ, ReachEv F U h₀ τ E h ∧ stepEv F E h = .done := by
  unfold descendEv at hd
  split_ifs at hd with hz
  have h0 : ∀ j, h₀ j ≠ 0 := by
    intro j hj
    apply hz
    simp only [List.any_eq_true, List.mem_finRange, decide_eq_true_eq, true_and]
    exact ⟨j, hj⟩
  exact loopEv_reach fuel 0 _ _ (ReachEv.start h0) hd

section Reach

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n}
include hU

/-- **Invariants of the reachable outer states** (`PHASE-PROOF.md` §11; any fuels): a frame, heights in
`[1, 2^Z)`, entries `|E a b| ≤ s·4^((Z+1)τ)`, and `τ + Phi E h ≤ 22·n·(n+1)·Z + n`. -/
theorem ReachEv.bounds {F : EvFuel} {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z) {s : ℤ}
    (hs : ∀ i j, |U i j| ≤ s) {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachEv F U h₀ τ E h) :
    (∃ Mt, FInv U h₀ E h Mt) ∧ (∀ j, 0 < h j ∧ h j < 2 ^ Z) ∧ (∀ a b, |E a b| ≤ s * 4 ^ ((Z + 1) * τ)) ∧
      τ + Phi E h ≤ 22 * n * (n + 1) * Z + n := by
  induction hR with
  | start h0 =>
    have hFi := finv_init hU h0
    refine ⟨⟨_, hFi⟩, fun j => ⟨hFi.pos j, by rw [signMat_heights]; exact hZ j⟩, fun a b => ?_, ?_⟩
    · have := abs_congr_le (M := signMat h₀) hs (fun a => le_of_eq (colN_signMat h₀ a)) a b
      simpa using this
    · have := Phi_start_le hU h0 hZ; omega
  | step hR' hst ih =>
    rename_i τ E h M
    obtain ⟨⟨Mt, hFi⟩, hh, hE, hPhi⟩ := ih
    obtain ⟨-, -, hE', hh'⟩ := stepEv_bounds hU F hFi (fun j => (hh j).2) hE hst
    have hlt := (Phi_stepEv hU hFi hst).1
    refine ⟨⟨_, stepEv_frame hU hFi hst⟩, fun j => ⟨(hh' j).1, lt_of_le_of_lt (hh' j).2 (hh j).2⟩,
      fun a b => ?_, by omega⟩
    have := hE' a b
    calc |(Mᵀ * E * M) a b| ≤ 4 ^ (Z + 1) * (s * 4 ^ ((Z + 1) * τ)) := this
      _ = s * 4 ^ ((Z + 1) * (τ + 1)) := by rw [mul_add, mul_one, pow_add]; ring

/-- **The number of frame writes** before any reachable state is `≤ 22·n·(n+1)·Z + n`. -/
theorem ReachEv.tau_le {F : EvFuel} {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z)
    {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachEv F U h₀ τ E h) : τ ≤ 22 * n * (n + 1) * Z + n := by
  have := (hR.bounds hU hZ (s := ∑ i, ∑ j, |U i j|) (fun i j => le_trans
    (single_le_sum (f := fun j => |U i j|) (fun _ _ => abs_nonneg _) (mem_univ j))
    (single_le_sum (f := fun i => ∑ j, |U i j|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      (mem_univ i)))).2.2.2
  omega

/-- **Entries of the reachable Euler matrices**: `|E a b| ≤ s·4^((Z+1)(22n(n+1)Z + n))`. -/
theorem ReachEv.E_le {F : EvFuel} {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z) {s : ℤ}
    (hs : ∀ i j, |U i j| ≤ s) {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachEv F U h₀ τ E h) (a b : Fin n) :
    |E a b| ≤ s * 4 ^ ((Z + 1) * (22 * n * (n + 1) * Z + n)) := by
  have h1 := (hR.bounds hU hZ hs).2.2.1 a b
  have hs0 : 0 ≤ s := le_trans (abs_nonneg _) (hs a b)
  have := hR.tau_le hU hZ
  calc |E a b| ≤ s * 4 ^ ((Z + 1) * τ) := h1
    _ ≤ s * 4 ^ ((Z + 1) * (22 * n * (n + 1) * Z + n)) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ this)) hs0

/-- **The size parameter of a reachable call context**: `K = 2^(Z+1)·s·4^((Z+1)(22n(n+1)Z + n))` (PBITS'). -/
theorem ReachEv.ctxK {F : EvFuel} {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z) {s : ℤ}
    (hs : ∀ i j, |U i j| ≤ s) {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachEv F U h₀ τ E h) {x y : Fin n}
    (hc : choosePair E h = some (x, y)) :
    CtxK ⟨E, h, y⟩ (2 ^ (Z + 1) * s * 4 ^ ((Z + 1) * (22 * n * (n + 1) * Z + n))) := by
  obtain ⟨⟨Mt, hFi⟩, hh, -, -⟩ := hR.bounds hU hZ hs
  have hE := hR.E_le hU hZ hs
  have hs1 : 1 ≤ s := by have := hs y y; rw [hU y] at this; simpa using this
  set P : ℤ := 4 ^ ((Z + 1) * (22 * n * (n + 1) * Z + n)) with hPdef
  have hP1 : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hZ1 : (1 : ℤ) ≤ 2 ^ Z := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℤ) ^ (Z + 1) = 2 * 2 ^ Z := by rw [pow_succ]; ring
  have hsP : 1 ≤ s * P := by nlinarith
  refine ⟨ctxOK_of_frame hU (c := ⟨E, h, y⟩) hFi hc, ?_, fun a b => ?_, fun j => ?_⟩
  · rw [h2]; nlinarith
  · show |symA E a b| ≤ _
    simp only [symA, Matrix.add_apply, transpose_apply]
    have h1 := hE a b; have h3 := hE b a
    calc |E a b + E b a| ≤ |E a b| + |E b a| := abs_add_le _ _
      _ ≤ 2 * (s * P) := by linarith
      _ ≤ 2 ^ (Z + 1) * s * P := by rw [h2]; nlinarith
  · show h j ≤ _
    have := (hh j).2
    rw [h2]; nlinarith

end Reach

/-! ### The budgeted rule visits only states of the unbudgeted one -/

/-- **The budgeted outer loop visits only reachable states** (of the unbudgeted rule with the same fuels): every
state at which `loopEvL3` is entered from a reachable state is reachable, and so is a returned one. -/
lemma loopEvL3_reach {F : EvFuel} {U : Mat n} {h₀ : Vec n} :
    ∀ (fuel τ : ℕ) (E : Mat n) (h : Vec n) (Ne Na Ni : ℕ) {E' : Mat n} {h' : Vec n}, ReachEv F U h₀ τ E h →
      (loopEvL3 F fuel E h Ne Na Ni).1 = .ok E' h' → ∃ τ', ReachEv F U h₀ τ' E' h'
  | 0, _, _, _, _, _, _, _, _, _, hl => by simp [loopEvL3] at hl
  | f + 1, τ, E, h, Ne, Na, Ni, E', h', hR, hl => by
    simp only [loopEvL3] at hl
    rcases hs : stepEvL3 F E h Ne Na Ni with ⟨o, m⟩
    rw [hs] at hl
    rcases o with _ | _ | M | _
    · simp only [Res.ok.injEq] at hl; obtain ⟨rfl, rfl⟩ := hl; exact ⟨τ, hR⟩
    · simp at hl
    · simp only at hl
      have hst : stepEv F E h = .next M := stepEvL3_next (by rw [hs])
      exact loopEvL3_reach f (τ + 1) _ _ _ _ _ (hR.step hst) hl
    · simp at hl

/-- **The outer states of the budgeted rule** `descendEvWK` (with the worklist replay) **are reachable states of
`descendEvW`** (`ReachEv F.work`): the step of every visited state is the unbudgeted one, so a state visited after
`τ` writes is `ReachEv F.work U h₀ τ`. Stated as: the steps of `loopEvL3` from a reachable state are steps of
`stepEv`, and returned states are reachable. -/
lemma descendEvWK_reach {F : EvFuel} {U : Mat n} {h₀ : Vec n} {fuel Ne Na Ni : ℕ} {E : Mat n} {h : Vec n}
    (hd : descendEvWK F U h₀ fuel Ne Na Ni = .ok E h) : ∃ τ, ReachEv F.work U h₀ τ E h := by
  unfold descendEvWK descendEvWKRun at hd
  split_ifs at hd with hu
  · unfold descendEvL3Run at hd
    split_ifs at hd with hz
    have h0 : ∀ j, h₀ j ≠ 0 := by
      intro j hj
      apply hz
      simp only [List.any_eq_true, List.mem_finRange, decide_eq_true_eq, true_and]
      exact ⟨j, hj⟩
    exact loopEvL3_reach fuel 0 _ _ _ _ _ (ReachEv.start h0) hd

end QuiverMutation.SimpleDesc.Evict
