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

end QuiverMutation.SimpleDesc.Phase
