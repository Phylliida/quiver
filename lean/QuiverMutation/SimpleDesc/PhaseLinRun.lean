import QuiverMutation.SimpleDesc.PhaseLinCall
import QuiverMutation.SimpleDesc.PhaseOuter
import QuiverMutation.SimpleDesc.PhaseValid
import QuiverMutation.SimpleDesc.PhaseSound

/-!
# LPB: the run model (`LPB-PROOF.md` §1, item 1 of the LPB3 handoff)

The outer loop `loopPh` as a trajectory `traj F s τ` of outer states `(E, h, Mt)` (frame, heights, ghost matrix);
`Alive F s τ`: all iterations before `τ` made a frame write. Then

* `loopCnt_eq_sum`: the phase count of the loop is the sum of the step counts over the alive times;
* `alive_frame`: along alive times the frame invariant holds and `τ + Phi(τ) ≤ Phi(0)` (so `τ ≤ Phi(0)`);
* per call, the deterministic reset sequences `Ctx.wsq`/`Ctx.asq` and the number of resets `Ctx.nres`, with
  `call_spec`: the reset trace (`CallTrace`), `#phases ≤ #resets + 1`, and the final phase with `LQ`.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset

variable {n : ℕ}

/-- An outer state: frame `E`, heights `h`, ghost matrix `Mt`. -/
structure OSt (n : ℕ) where
  E : Mat n
  h : Vec n
  Mt : Mat n

/-- One outer iteration on states (stay put if it does not write). -/
def ostep (F : Fuel) (s : OSt n) : OSt n :=
  match stepPh F s.E s.h with
  | .next M => ⟨Mᵀ * s.E * M, s.h ᵥ* M, s.Mt * M⟩
  | _ => s

/-- The trajectory of the outer loop. -/
def traj (F : Fuel) (s : OSt n) : ℕ → OSt n
  | 0 => s
  | τ + 1 => ostep F (traj F s τ)

/-- The iteration from `s` writes. -/
def IsNext (F : Fuel) (s : OSt n) : Prop := ∃ M, stepPh F s.E s.h = .next M

/-- All iterations before `τ` wrote. -/
def Alive (F : Fuel) (s : OSt n) (τ : ℕ) : Prop := ∀ σ < τ, IsNext F (traj F s σ)

lemma traj_succ' (F : Fuel) (s : OSt n) : ∀ τ, traj F s (τ + 1) = traj F (ostep F s) τ
  | 0 => rfl
  | τ + 1 => by rw [traj, traj_succ' F s τ]; rfl

lemma alive_succ {F : Fuel} {s : OSt n} {τ : ℕ} :
    Alive F s (τ + 1) ↔ IsNext F s ∧ Alive F (ostep F s) τ := by
  constructor
  · intro h
    refine ⟨h 0 (by omega), fun σ hσ => ?_⟩
    rw [← traj_succ']; exact h (σ + 1) (by omega)
  · rintro ⟨h0, h⟩ σ hσ
    rcases σ with _ | σ
    · exact h0
    · rw [traj_succ']; exact h σ (by omega)

lemma alive_mono {F : Fuel} {s : OSt n} {τ τ' : ℕ} (h : Alive F s τ) (hle : τ' ≤ τ) : Alive F s τ' :=
  fun σ hσ => h σ (by omega)

lemma alive_zero (F : Fuel) (s : OSt n) : Alive F s 0 := fun _ h => absurd h (Nat.not_lt_zero _)

open Classical in
/-- **The phase count of the loop** is the sum of the step counts over the alive times. -/
theorem loopCnt_eq_sum (F : Fuel) : ∀ (fuel : ℕ) (s : OSt n),
    loopCnt F fuel s.E s.h =
      ∑ τ ∈ range fuel, if Alive F s τ then stepCnt F (traj F s τ).E (traj F s τ).h else 0
  | 0, s => by simp [loopCnt]
  | f + 1, s => by
    rw [sum_range_succ', if_pos (alive_zero F s)]
    simp only [loopCnt]
    rw [show traj F s 0 = s from rfl]
    rcases hs : stepPh F s.E s.h with _ | _ | M | _
    all_goals simp only
    · rw [add_comm]; congr 1
      refine (sum_eq_zero fun τ _ => ?_).symm
      rw [if_neg]; intro h; obtain ⟨M, hM⟩ := (alive_succ.1 h).1; rw [hs] at hM; simp at hM
    · rw [add_comm]; congr 1
      refine (sum_eq_zero fun τ _ => ?_).symm
      rw [if_neg]; intro h; obtain ⟨M, hM⟩ := (alive_succ.1 h).1; rw [hs] at hM; simp at hM
    · have hN : IsNext F s := ⟨M, hs⟩
      have ho : ostep F s = ⟨Mᵀ * s.E * M, s.h ᵥ* M, s.Mt * M⟩ := by simp [ostep, hs]
      rw [add_comm]; congr 1
      have ih := loopCnt_eq_sum F f (ostep F s)
      rw [ho] at ih; simp only at ih
      rw [ih]
      refine sum_congr rfl fun τ _ => ?_
      rw [traj_succ', ho]
      by_cases ha : Alive F ⟨Mᵀ * s.E * M, s.h ᵥ* M, s.Mt * M⟩ τ
      · rw [if_pos ha, if_pos (alive_succ.2 ⟨hN, by rw [ho]; exact ha⟩)]
      · rw [if_neg ha, if_neg (fun h => ha (by have := (alive_succ.1 h).2; rwa [ho] at this))]
    · rw [add_comm]; congr 1
      refine (sum_eq_zero fun τ _ => ?_).symm
      rw [if_neg]; intro h; obtain ⟨M, hM⟩ := (alive_succ.1 h).1; rw [hs] at hM; simp at hM

section Frame

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n}
include hU

/-- One written step: the frame invariant, the potential drop and nonincreasing heights. -/
lemma ostep_frame {F : Fuel} (hcorr : 96 * n ^ 2 < F.corr) (hFu : FuelOK F n) {s : OSt n}
    (hFi : FInv U h₀ s.E s.h s.Mt) (hN : IsNext F s) :
    FInv U h₀ (ostep F s).E (ostep F s).h (ostep F s).Mt ∧ Phi (ostep F s).E (ostep F s).h < Phi s.E s.h ∧
      ∀ l, (ostep F s).h l ≤ s.h l := by
  obtain ⟨M, hM⟩ := hN
  have ho : ostep F s = ⟨Mᵀ * s.E * M, s.h ᵥ* M, s.Mt * M⟩ := by simp [ostep, hM]
  rw [ho]
  exact ⟨stepPh_frame hU hFi hM, Phi_step hU hcorr hFu hFi hM⟩

/-- **Along alive times** the frame invariant holds and every write lowers the potential. -/
theorem alive_frame {F : Fuel} (hcorr : 96 * n ^ 2 < F.corr) (hFu : FuelOK F n) {s : OSt n}
    (hFi : FInv U h₀ s.E s.h s.Mt) : ∀ τ, Alive F s τ →
      FInv U h₀ (traj F s τ).E (traj F s τ).h (traj F s τ).Mt ∧
        τ + Phi (traj F s τ).E (traj F s τ).h ≤ Phi s.E s.h
  | 0, _ => ⟨hFi, by simp [traj]⟩
  | τ + 1, h => by
    obtain ⟨ih1, ih2⟩ := alive_frame hcorr hFu hFi τ (alive_mono h (by omega))
    obtain ⟨h1, h2, -⟩ := ostep_frame hU hcorr hFu ih1 (h τ (by omega))
    exact ⟨h1, by simp only [traj]; omega⟩

end Frame

/-! ### The reset sequence of a call -/

namespace Ctx

variable (c : Ctx n)

/-- The phase starts of a call: iterate `phase` from `0` while it resets. -/
def wsq (F : Fuel) : ℕ → Vec n
  | 0 => 0
  | φ + 1 =>
    match c.phase F (wsq F φ) with
    | .reset W' _ => W'
    | _ => wsq F φ

/-- The occupied set of the reset ending phase `φ`. -/
def asq (F : Fuel) (φ : ℕ) : Finset (Fin n) :=
  match c.phase F (c.wsq F φ) with
  | .reset _ A => A
  | _ => ∅

/-- The number of resets of the call `callLoop F F.phases 0`. -/
def nres (F : Fuel) : ℕ :=
  match c.callLoop F F.phases 0 with
  | .ok _ _ => c.callCnt F F.phases 0 - 1
  | _ => c.callCnt F F.phases 0

end Ctx

lemma CallTrace.eq_wsq {U Mt : Mat n} {c : Ctx n} {F : Fuel} {N : ℕ} {Ws : ℕ → Vec n}
    {As : ℕ → Finset (Fin n)} (ct : CallTrace U Mt c F 0 N Ws As) :
    (∀ φ ≤ N, Ws φ = c.wsq F φ) ∧ ∀ φ < N, As φ = c.asq F φ := by
  have h1 : ∀ φ ≤ N, Ws φ = c.wsq F φ := by
    intro φ
    induction φ with
    | zero => intro _; rw [ct.start]; rfl
    | succ φ ih =>
      intro hφ
      have e := ct.reset φ (by omega)
      rw [ih (by omega)] at e
      show Ws (φ + 1) = (match c.phase F (c.wsq F φ) with
        | .reset W' _ => W'
        | _ => c.wsq F φ)
      rw [e]
  refine ⟨h1, fun φ hφ => ?_⟩
  have e := ct.reset φ hφ
  rw [h1 φ hφ.le] at e
  simp only [Ctx.asq, e]

lemma CallTrace.to_wsq {U Mt : Mat n} {c : Ctx n} {F : Fuel} {N : ℕ} {Ws : ℕ → Vec n}
    {As : ℕ → Finset (Fin n)} (ct : CallTrace U Mt c F 0 N Ws As) :
    CallTrace U Mt c F 0 N (c.wsq F) (c.asq F) := by
  obtain ⟨h1, h2⟩ := ct.eq_wsq
  refine ⟨rfl, fun φ hφ => ?_, fun φ hφ => ?_, fun φ hφ => ?_⟩
  · rw [← h1 φ hφ.le, ← h1 (φ + 1) hφ, ← h2 φ hφ]; exact ct.reset φ hφ
  · rw [← h1 φ hφ.le, ← h1 (φ + 1) hφ, ← h2 φ hφ]; exact ct.tr φ hφ
  · rw [← h1 φ hφ]; exact ct.legal φ hφ

section Call

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {P : Mat n} (hV : Valid U h₀ P) {Mt : Mat n}
  {c : Ctx n} (hF : FInv U h₀ c.E c.h Mt) {x : Fin n} (hc : choosePair c.E c.h = some (x, c.y))
include hU hV hF hc

/-- **The call model**: the reset trace along `wsq`, `#phases ≤ #resets + 1`, and the final phase (with the
pre-flip end predicate `LQ`) if the call ends. -/
theorem call_spec {F : Fuel} (hcorr : 96 * n ^ 2 < F.corr) (hFu : FuelOK F n)
    (hcall : ∃ j, c.inS j ∧ 0 < c.p 0 j) :
    CallTrace U Mt c F 0 (c.nres F) (c.wsq F) (c.asq F) ∧ c.callCnt F F.phases 0 ≤ c.nres F + 1 ∧
      ∀ W ε, c.callLoop F F.phases 0 = .ok W ε →
        c.phase F (c.wsq F (c.nres F)) = .stop W ε ∧ LQ U Mt c (c.wsq F (c.nres F)) W ε := by
  have hcO := ctxOK_of_frame hU hF hc
  have hT := tp_start hcO hcall
  have hL := legal_zero U Mt c.y
  rcases hcl : c.callLoop F F.phases 0 with ⟨W, ε⟩ | _ | _
  · obtain ⟨N, Ws, As, ct, -, hst, hq, hcnt⟩ := call_trace_ok hU hV hF hc hcorr hFu _ _ _ _ hT hL hcl
    have hN : c.nres F = N := by simp only [Ctx.nres, hcl, hcnt]; omega
    rw [hN]
    obtain ⟨h1, -⟩ := ct.eq_wsq
    refine ⟨ct.to_wsq, by omega, fun W' ε' h => ?_⟩
    simp only [Ctx.CO.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    rw [← h1 N le_rfl]; exact ⟨hst, hq⟩
  · exact absurd hcl (callLoop_valid hU hV hF hc F _)
  · obtain ⟨Ws, As, ct, hcnt⟩ := call_trace_oof hU hV hF hc hcorr hFu _ _ hT hL hcl
    have hN : c.nres F = F.phases := by simp only [Ctx.nres, hcl, hcnt]
    rw [hN]
    exact ⟨ct.to_wsq, by omega, fun W' ε' h => by simp at h⟩

end Call

lemma Ctx.callCnt_le (c : Ctx n) (F : Fuel) : ∀ k (W : Vec n), c.callCnt F k W ≤ k
  | 0, _ => le_rfl
  | k + 1, W => by
    unfold Ctx.callCnt
    split
    · rename_i W' A heq; have := Ctx.callCnt_le c F k W'; omega
    · omega

lemma Ctx.nres_le (c : Ctx n) (F : Fuel) : c.nres F ≤ F.phases := by
  have := c.callCnt_le F F.phases 0
  unfold Ctx.nres; split <;> omega

/-! ### The run -/

/-- The hypotheses of the run: unit diagonal, a valid input, inner fuels, and the frame invariant at the start. -/
structure RunOK (U : Mat n) (h₀ : Vec n) (P : Mat n) (F : Fuel) (s : OSt n) : Prop where
  hU : ∀ i, U i i = 1
  hV : Valid U h₀ P
  corr : 96 * n ^ 2 < F.corr
  fu : FuelOK F n
  fi : FInv U h₀ s.E s.h s.Mt

lemma ostep_of_not {F : Fuel} {s : OSt n} (h : ¬ IsNext F s) : ostep F s = s := by
  unfold ostep
  split
  · rename_i M hM; exact absurd ⟨M, hM⟩ h
  all_goals rfl

section RunSec

variable {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : Fuel} {s : OSt n}

/-- The frame invariant at every time (the trajectory is frozen after the end). -/
lemma RunOK.finv (hr : RunOK U h₀ P F s) : ∀ τ, FInv U h₀ (traj F s τ).E (traj F s τ).h (traj F s τ).Mt
  | 0 => hr.fi
  | τ + 1 => by
    by_cases hN : IsNext F (traj F s τ)
    · exact (ostep_frame hr.hU hr.corr hr.fu (hr.finv τ) hN).1
    · show FInv U h₀ (ostep F (traj F s τ)).E (ostep F (traj F s τ)).h (ostep F (traj F s τ)).Mt
      rw [ostep_of_not hN]; exact hr.finv τ

/-- Heights never increase. -/
lemma RunOK.hmono (hr : RunOK U h₀ P F s) (τ : ℕ) (l : Fin n) :
    (traj F s (τ + 1)).h l ≤ (traj F s τ).h l := by
  by_cases hN : IsNext F (traj F s τ)
  · exact (ostep_frame hr.hU hr.corr hr.fu (hr.finv τ) hN).2.2 l
  · show (ostep F (traj F s τ)).h l ≤ _
    rw [ostep_of_not hN]

lemma RunOK.hanti (hr : RunOK U h₀ P F s) {τ τ' : ℕ} (hle : τ ≤ τ') (l : Fin n) :
    (traj F s τ').h l ≤ (traj F s τ).h l := by
  induction τ', hle using Nat.le_induction with
  | base => exact le_rfl
  | succ τ' _ ih => exact le_trans (hr.hmono τ' l) ih

lemma RunOK.alive_le (hr : RunOK U h₀ P F s) {τ : ℕ} (h : Alive F s τ) : τ ≤ Phi s.E s.h := by
  have := (alive_frame hr.hU hr.corr hr.fu hr.fi τ h).2; omega

variable [NeZero n]

/-- The call context at time `τ` (target from `choosePair`). -/
def ctxAt (F : Fuel) (s : OSt n) (τ : ℕ) : Ctx n :=
  ⟨(traj F s τ).E, (traj F s τ).h, ((choosePair (traj F s τ).E (traj F s τ).h).map Prod.snd).getD 0⟩

/-- Time `τ` is an alive call. -/
def CallAt (F : Fuel) (s : OSt n) (τ : ℕ) : Prop :=
  Alive F s τ ∧ ∃ x, choosePair (ctxAt F s τ).E (ctxAt F s τ).h = some (x, (ctxAt F s τ).y) ∧
    (ctxAt F s τ).h x ≠ (ctxAt F s τ).h (ctxAt F s τ).y ∧ ∃ j, (ctxAt F s τ).inS j ∧ 0 < (ctxAt F s τ).p 0 j

open Classical in
/-- **The resets of the run** (alive calls before `B`, `φ <` number of resets). -/
noncomputable def Rs (F : Fuel) (s : OSt n) (B : ℕ) : Finset (ℕ × ℕ) :=
  ((range B) ×ˢ (range F.phases)).filter (fun R => CallAt F s R.1 ∧ R.2 < (ctxAt F s R.1).nres F)

/-- The step count is at most `#resets + 1` at a call and `0` otherwise. -/
lemma stepCnt_le (hr : RunOK U h₀ P F s) {τ : ℕ} (ha : Alive F s τ) :
    stepCnt F (traj F s τ).E (traj F s τ).h ≤
      (open Classical in if CallAt F s τ then (ctxAt F s τ).nres F + 1 else 0) := by
  unfold stepCnt
  rcases hc : choosePair (traj F s τ).E (traj F s τ).h with _ | ⟨x, y⟩
  · simp
  simp only
  by_cases h1 : (traj F s τ).h x = (traj F s τ).h y
  · rw [if_pos h1]; exact Nat.zero_le _
  rw [if_neg h1]
  by_cases h2 : ∀ j, (⟨(traj F s τ).E, (traj F s τ).h, y⟩ : Ctx n).inS j → symA (traj F s τ).E y j ≤ 0
  · rw [if_pos h2]; exact Nat.zero_le _
  rw [if_neg h2]
  have hcx : (ctxAt F s τ) = ⟨(traj F s τ).E, (traj F s τ).h, y⟩ := by
    simp only [ctxAt, hc]; rfl
  have hcall : ∃ j, (ctxAt F s τ).inS j ∧ 0 < (ctxAt F s τ).p 0 j := by
    push Not at h2
    obtain ⟨j, hj, hp⟩ := h2
    refine ⟨j, by rw [hcx]; exact hj, ?_⟩
    rw [hcx]; simpa [Ctx.p, Ctx.G] using hp
  have hc' : choosePair (ctxAt F s τ).E (ctxAt F s τ).h = some (x, (ctxAt F s τ).y) := by
    rw [hcx]; exact hc
  have hC : CallAt F s τ := ⟨ha, x, hc', by rw [hcx]; exact h1, hcall⟩
  rw [if_pos hC, ← hcx]
  exact (call_spec hr.hU hr.hV (hr.finv τ) hc' hr.corr hr.fu hcall).2.1

open Classical in
lemma card_Rs (F : Fuel) (s : OSt n) (B : ℕ) :
    (Rs F s B).card = ∑ τ ∈ range B, if CallAt F s τ then (ctxAt F s τ).nres F else 0 := by
  unfold Rs
  rw [card_filter, sum_product]
  refine sum_congr rfl fun τ _ => ?_
  by_cases hC : CallAt F s τ
  · simp only [hC, true_and, if_true]
    rw [← card_filter, show (range F.phases).filter (fun φ => φ < (ctxAt F s τ).nres F) =
      range ((ctxAt F s τ).nres F) from ?_, card_range]
    ext φ; simp only [mem_filter, mem_range]
    have := (ctxAt F s τ).nres_le F; omega
  · simp [hC]

/-- **Phase evaluations ≤ alive times + resets.** -/
theorem loopCnt_le_Rs (hr : RunOK U h₀ P F s) (fuel : ℕ) :
    loopCnt F fuel s.E s.h ≤ (Phi s.E s.h + 1) + (Rs F s (Phi s.E s.h + 1)).card := by
  classical
  set B := Phi s.E s.h + 1
  rw [loopCnt_eq_sum, card_Rs]
  set g : ℕ → ℕ := fun τ => if CallAt F s τ then (ctxAt F s τ).nres F + 1 else 0 with hg
  have h1 : ∀ τ, (if Alive F s τ then stepCnt F (traj F s τ).E (traj F s τ).h else 0) ≤ g τ := fun τ => by
    split_ifs with ha
    · exact stepCnt_le hr ha
    · exact Nat.zero_le _
  have h2 : ∀ τ, B ≤ τ → g τ = 0 := fun τ hτ => by
    simp only [hg]; rw [if_neg]; intro hC; have := hr.alive_le hC.1; omega
  calc ∑ τ ∈ range fuel, (if Alive F s τ then stepCnt F (traj F s τ).E (traj F s τ).h else 0)
      ≤ ∑ τ ∈ range fuel, g τ := sum_le_sum fun τ _ => h1 τ
    _ ≤ ∑ τ ∈ range B, g τ := by
        rw [← sum_filter_add_sum_filter_not (range fuel) (· < B)]
        have e : ∑ τ ∈ (range fuel).filter (fun τ => ¬ τ < B), g τ = 0 :=
          sum_eq_zero fun τ hτ => h2 τ (by simp at hτ; omega)
        rw [e, add_zero]
        exact sum_le_sum_of_subset (fun τ hτ => by simp at hτ ⊢; omega)
    _ = ∑ τ ∈ range B, (1 * (if CallAt F s τ then 1 else 0) +
          (if CallAt F s τ then (ctxAt F s τ).nres F else 0)) := by
        refine sum_congr rfl fun τ _ => ?_
        simp only [hg]; split_ifs <;> omega
    _ ≤ B + ∑ τ ∈ range B, (if CallAt F s τ then (ctxAt F s τ).nres F else 0) := by
        rw [sum_add_distrib]
        have : ∑ τ ∈ range B, 1 * (if CallAt F s τ then 1 else 0) ≤ ∑ τ ∈ range B, 1 :=
          sum_le_sum fun τ _ => by split_ifs <;> omega
        simp only [sum_const, card_range, smul_eq_mul, mul_one] at this
        omega

end RunSec

end QuiverMutation.SimpleDesc.Phase
