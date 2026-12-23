import QuiverMutation.SimpleDesc.EvictCount
import QuiverMutation.SimpleDesc.PhaseLinRun

/-!
# LEVICT: the run model (copy of `PhaseLinRun.lean` for `stepEv`)

The outer loop `loopEv` as a trajectory `etraj F s τ` of outer states `(E, h, Mt)`; `EAlive F s τ`: all iterations
before `τ` wrote. `loopEvCnt_eq_sum`: the counts of the loop are the sums of the step counts over the alive times;
`ealive_frame`: the frame invariant and `τ + Phi(τ) ≤ Phi(0)` along alive times. **Events** of the run: `ERs F s B`,
pairs `(τ, α * n + e)` (alive call at `τ < B`, selection time `α`, `e`-th eviction); `card_ERs`,
`loopEvCnt_le_ERs`: `#events ≤ #ERs` and `#admissions ≤ n·B + 9·#ERs` with `B = Phi + 1`.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase

open Matrix Finset

variable {n : ℕ}

/-- An outer state: frame `E`, heights `h`, ghost matrix `Mt`. -/
structure OSt (n : ℕ) where
  E : Mat n
  h : Vec n
  Mt : Mat n

/-- One outer iteration on states (stay put if it does not write). -/
def eostep (F : EvFuel) (s : OSt n) : OSt n :=
  match stepEv F s.E s.h with
  | .next M => ⟨Mᵀ * s.E * M, s.h ᵥ* M, s.Mt * M⟩
  | _ => s

/-- The trajectory of the outer loop. -/
def etraj (F : EvFuel) (s : OSt n) : ℕ → OSt n
  | 0 => s
  | τ + 1 => eostep F (etraj F s τ)

/-- The iteration from `s` writes. -/
def EIsNext (F : EvFuel) (s : OSt n) : Prop := ∃ M, stepEv F s.E s.h = .next M

/-- All iterations before `τ` wrote. -/
def EAlive (F : EvFuel) (s : OSt n) (τ : ℕ) : Prop := ∀ σ < τ, EIsNext F (etraj F s σ)

lemma etraj_succ' (F : EvFuel) (s : OSt n) : ∀ τ, etraj F s (τ + 1) = etraj F (eostep F s) τ
  | 0 => rfl
  | τ + 1 => by rw [etraj, etraj_succ' F s τ]; rfl

lemma ealive_succ {F : EvFuel} {s : OSt n} {τ : ℕ} :
    EAlive F s (τ + 1) ↔ EIsNext F s ∧ EAlive F (eostep F s) τ := by
  constructor
  · intro h
    refine ⟨h 0 (by omega), fun σ hσ => ?_⟩
    rw [← etraj_succ']; exact h (σ + 1) (by omega)
  · rintro ⟨h0, h⟩ σ hσ
    rcases σ with _ | σ
    · exact h0
    · rw [etraj_succ']; exact h σ (by omega)

lemma ealive_mono {F : EvFuel} {s : OSt n} {τ τ' : ℕ} (h : EAlive F s τ) (hle : τ' ≤ τ) : EAlive F s τ' :=
  fun σ hσ => h σ (by omega)

lemma ealive_zero (F : EvFuel) (s : OSt n) : EAlive F s 0 := fun _ h => absurd h (Nat.not_lt_zero _)

open Classical in
/-- **The phase count of the loop** is the sum of the step counts over the alive times. -/
theorem loopEvCnt_eq_sum (F : EvFuel) : ∀ (fuel : ℕ) (s : OSt n),
    loopEvCnt F fuel s.E s.h =
      ∑ τ ∈ range fuel, if EAlive F s τ then stepEvCnt F (etraj F s τ).E (etraj F s τ).h else 0
  | 0, s => by simp [loopEvCnt]
  | f + 1, s => by
    rw [sum_range_succ', if_pos (ealive_zero F s)]
    simp only [loopEvCnt]
    rw [show etraj F s 0 = s from rfl]
    rcases hs : stepEv F s.E s.h with _ | _ | M | _
    all_goals simp only
    · rw [add_comm]; congr 1
      refine (sum_eq_zero fun τ _ => ?_).symm
      rw [if_neg]; intro h; obtain ⟨M, hM⟩ := (ealive_succ.1 h).1; rw [hs] at hM; simp at hM
    · rw [add_comm]; congr 1
      refine (sum_eq_zero fun τ _ => ?_).symm
      rw [if_neg]; intro h; obtain ⟨M, hM⟩ := (ealive_succ.1 h).1; rw [hs] at hM; simp at hM
    · have hN : EIsNext F s := ⟨M, hs⟩
      have ho : eostep F s = ⟨Mᵀ * s.E * M, s.h ᵥ* M, s.Mt * M⟩ := by simp [eostep, hs]
      rw [add_comm]; congr 1
      have ih := loopEvCnt_eq_sum F f (eostep F s)
      rw [ho] at ih; simp only at ih
      rw [ih]
      refine sum_congr rfl fun τ _ => ?_
      rw [etraj_succ', ho]
      by_cases ha : EAlive F ⟨Mᵀ * s.E * M, s.h ᵥ* M, s.Mt * M⟩ τ
      · rw [if_pos ha, if_pos (ealive_succ.2 ⟨hN, by rw [ho]; exact ha⟩)]
      · rw [if_neg ha, if_neg (fun h => ha (by have := (ealive_succ.1 h).2; rwa [ho] at this))]
    · rw [add_comm]; congr 1
      refine (sum_eq_zero fun τ _ => ?_).symm
      rw [if_neg]; intro h; obtain ⟨M, hM⟩ := (ealive_succ.1 h).1; rw [hs] at hM; simp at hM

section Frame

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n}
include hU

/-- One written step: the frame invariant, the potential drop and nonincreasing heights. -/
lemma eostep_frame {F : EvFuel} {s : OSt n}
    (hFi : FInv U h₀ s.E s.h s.Mt) (hN : EIsNext F s) :
    FInv U h₀ (eostep F s).E (eostep F s).h (eostep F s).Mt ∧ Phi (eostep F s).E (eostep F s).h < Phi s.E s.h ∧
      ∀ l, (eostep F s).h l ≤ s.h l := by
  obtain ⟨M, hM⟩ := hN
  have ho : eostep F s = ⟨Mᵀ * s.E * M, s.h ᵥ* M, s.Mt * M⟩ := by simp [eostep, hM]
  rw [ho]
  exact ⟨stepEv_frame hU hFi hM, Phi_stepEv hU hFi hM⟩

/-- **Along alive times** the frame invariant holds and every write lowers the potential. -/
theorem ealive_frame {F : EvFuel} {s : OSt n}
    (hFi : FInv U h₀ s.E s.h s.Mt) : ∀ τ, EAlive F s τ →
      FInv U h₀ (etraj F s τ).E (etraj F s τ).h (etraj F s τ).Mt ∧
        τ + Phi (etraj F s τ).E (etraj F s τ).h ≤ Phi s.E s.h
  | 0, _ => ⟨hFi, by simp [etraj]⟩
  | τ + 1, h => by
    obtain ⟨ih1, ih2⟩ := ealive_frame hFi τ (ealive_mono h (by omega))
    obtain ⟨h1, h2, -⟩ := eostep_frame hU ih1 (h τ (by omega))
    exact ⟨h1, by simp only [etraj]; omega⟩

end Frame
/-! ### The run -/

/-- The hypotheses of the run: unit diagonal, a valid input, inner fuels, and the frame invariant at the start. -/
structure ERunOK (U : Mat n) (h₀ : Vec n) (P : Mat n) (F : EvFuel) (s : OSt n) : Prop where
  hU : ∀ i, U i i = 1
  hV : Valid U h₀ P
  ag : AdmGood F n
  fi : FInv U h₀ s.E s.h s.Mt

lemma eostep_of_not {F : EvFuel} {s : OSt n} (h : ¬ EIsNext F s) : eostep F s = s := by
  unfold eostep
  split
  · rename_i M hM; exact absurd ⟨M, hM⟩ h
  all_goals rfl

section RunSec

variable {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n}

/-- The frame invariant at every time (the trajectory is frozen after the end). -/
lemma ERunOK.finv (hr : ERunOK U h₀ P F s) : ∀ τ, FInv U h₀ (etraj F s τ).E (etraj F s τ).h (etraj F s τ).Mt
  | 0 => hr.fi
  | τ + 1 => by
    by_cases hN : EIsNext F (etraj F s τ)
    · exact (eostep_frame hr.hU (hr.finv τ) hN).1
    · show FInv U h₀ (eostep F (etraj F s τ)).E (eostep F (etraj F s τ)).h (eostep F (etraj F s τ)).Mt
      rw [eostep_of_not hN]; exact hr.finv τ

/-- Heights never increase. -/
lemma ERunOK.hmono (hr : ERunOK U h₀ P F s) (τ : ℕ) (l : Fin n) :
    (etraj F s (τ + 1)).h l ≤ (etraj F s τ).h l := by
  by_cases hN : EIsNext F (etraj F s τ)
  · exact (eostep_frame hr.hU (hr.finv τ) hN).2.2 l
  · show (eostep F (etraj F s τ)).h l ≤ _
    rw [eostep_of_not hN]

lemma ERunOK.hanti (hr : ERunOK U h₀ P F s) {τ τ' : ℕ} (hle : τ ≤ τ') (l : Fin n) :
    (etraj F s τ').h l ≤ (etraj F s τ).h l := by
  induction τ', hle using Nat.le_induction with
  | base => exact le_rfl
  | succ τ' _ ih => exact le_trans (hr.hmono τ' l) ih

lemma ERunOK.alive_le (hr : ERunOK U h₀ P F s) {τ : ℕ} (h : EAlive F s τ) : τ ≤ Phi s.E s.h := by
  have := (ealive_frame hr.hU hr.fi τ h).2; omega

variable [NeZero n]

/-- The call context at time `τ` (target from `choosePair`). -/
def ectxAt (F : EvFuel) (s : OSt n) (τ : ℕ) : Ctx n :=
  ⟨(etraj F s τ).E, (etraj F s τ).h, ((choosePair (etraj F s τ).E (etraj F s τ).h).map Prod.snd).getD 0⟩

/-- Time `τ` is an alive call. -/
def ECallAt (F : EvFuel) (s : OSt n) (τ : ℕ) : Prop :=
  EAlive F s τ ∧ ∃ x, choosePair (ectxAt F s τ).E (ectxAt F s τ).h = some (x, (ectxAt F s τ).y) ∧
    (ectxAt F s τ).h x ≠ (ectxAt F s τ).h (ectxAt F s τ).y ∧ ∃ j, (ectxAt F s τ).inS j ∧ 0 < (ectxAt F s τ).p 0 j



lemma ecallAt_data (hr : ERunOK U h₀ P F s) {τ : ℕ} (hC : ECallAt F s τ) :
    ∃ x, choosePair (ectxAt F s τ).E (ectxAt F s τ).h = some (x, (ectxAt F s τ).y) ∧
      FInv U h₀ (ectxAt F s τ).E (ectxAt F s τ).h (etraj F s τ).Mt ∧
      ∃ j, (ectxAt F s τ).inS j ∧ 0 < (ectxAt F s τ).p 0 j := by
  obtain ⟨-, x, hc, -, hcall⟩ := hC
  exact ⟨x, hc, hr.finv τ, hcall⟩

end RunSec

/-! ### Events of the run -/

/-- `(α, e)` is an event of the call `c`: an evaluated selection step `α ≤ nadm` and `e <` its number of events. -/
def IsEvent (c : Ctx n) (F : EvFuel) (α e : ℕ) : Prop := α ≤ c.nadm F ∧ α < F.adm ∧ e < evN c F (c.esq F α)

lemma sum_range_mul_eq (f : ℕ → ℕ) (m : ℕ) : ∀ A, ∑ c ∈ range (A * m), f c = ∑ α ∈ range A, ∑ e ∈ range m, f (α * m + e)
  | 0 => by simp
  | A + 1 => by
    rw [add_mul, one_mul, sum_range_add, sum_range_mul_eq f m A, sum_range_succ]

open Classical in
/-- The events of a call number `(evCnt c F F.adm St.init).1`. -/
lemma card_events (c : Ctx n) (F : EvFuel) (hn : ∀ α ≤ c.nadm F, evN c F (c.esq F α) < n) :
    ((range (F.adm * n)).filter (fun code => IsEvent c F (code / n) (code % n))).card =
      (evCnt c F F.adm St.init).1 := by
  classical
  have hn0 : 0 < n := by have := hn 0 (Nat.zero_le _); omega
  rw [card_filter, sum_range_mul_eq _ n F.adm, evCnt_eq, Prod.fst_sum]
  have e1 : ∀ α ∈ range F.adm, ∑ e ∈ range n,
      (if IsEvent c F ((α * n + e) / n) ((α * n + e) % n) then 1 else 0) =
      if α ≤ c.nadm F then evN c F (c.esq F α) else 0 := by
    intro α hα
    have hdiv : ∀ e < n, (α * n + e) / n = α ∧ (α * n + e) % n = e := fun e he => by
      constructor
      · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt he, zero_add]
      · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he]
    rw [sum_congr rfl fun e he => by rw [(hdiv e (mem_range.1 he)).1, (hdiv e (mem_range.1 he)).2]]
    simp only [mem_range] at hα
    split_ifs with hle
    · rw [← card_filter]
      have : (range n).filter (fun e => IsEvent c F α e) = range (evN c F (c.esq F α)) := by
        ext e; simp only [mem_filter, mem_range, IsEvent]
        have := hn α hle
        constructor
        · rintro ⟨-, -, -, h⟩; exact h
        · intro h; exact ⟨by omega, hle, hα, h⟩
      rw [this, card_range]
    · exact sum_eq_zero fun e _ => if_neg fun h => hle h.1
  rw [sum_congr rfl e1, ← sum_filter]
  have : (range F.adm).filter (fun α => α ≤ c.nadm F) = range (min (admCnt c F F.adm St.init + 1) F.adm) := by
    ext α; simp only [mem_filter, mem_range]
    have := nadm_le c F
    unfold Ctx.nadm at this ⊢
    omega
  rw [this]
  rfl

section RunEv

variable {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n} [NeZero n]

open Classical in
/-- **The events of the run** before `B`: `(τ, α * n + e)`. -/
noncomputable def ERs (F : EvFuel) (s : OSt n) (B : ℕ) : Finset (ℕ × ℕ) :=
  ((range B) ×ˢ (range (F.adm * n))).filter
    (fun R => ECallAt F s R.1 ∧ IsEvent (ectxAt F s R.1) F (R.2 / n) (R.2 % n))

lemma mem_ERs {B : ℕ} {R : ℕ × ℕ} : R ∈ ERs F s B ↔
    (R.1 < B ∧ R.2 < F.adm * n) ∧ ECallAt F s R.1 ∧ IsEvent (ectxAt F s R.1) F (R.2 / n) (R.2 % n) := by
  classical
  simp [ERs, mem_filter, mem_product]

/-- The step counts at alive times: those of the call at a call, `0` otherwise. -/
lemma stepEvCnt_eq {τ : ℕ} (ha : EAlive F s τ) :
    stepEvCnt F (etraj F s τ).E (etraj F s τ).h =
      (open Classical in if ECallAt F s τ then evCnt (ectxAt F s τ) F F.adm St.init else 0) := by
  unfold stepEvCnt
  rcases hc : choosePair (etraj F s τ).E (etraj F s τ).h with _ | ⟨x, y⟩
  · rw [if_neg]; · rfl
    rintro ⟨-, x', hc', -⟩
    have : (ectxAt F s τ).E = (etraj F s τ).E := rfl
    have : (ectxAt F s τ).h = (etraj F s τ).h := rfl
    simp_all
  have hcx : (ectxAt F s τ) = ⟨(etraj F s τ).E, (etraj F s τ).h, y⟩ := by
    simp only [ectxAt, hc]; rfl
  simp only
  by_cases h1 : (etraj F s τ).h x = (etraj F s τ).h y
  · rw [if_pos h1, if_neg]; · rfl
    rintro ⟨-, x', hc', hne, -⟩
    rw [hcx] at hc' hne; rw [hc] at hc'; simp only [Option.some.injEq, Prod.mk.injEq] at hc'
    obtain ⟨rfl, -⟩ := hc'; exact hne h1
  rw [if_neg h1]
  by_cases h2 : ∀ j, (⟨(etraj F s τ).E, (etraj F s τ).h, y⟩ : Ctx n).inS j → symA (etraj F s τ).E y j ≤ 0
  · rw [if_pos h2, if_neg]; · rfl
    rintro ⟨-, -, -, -, j, hj, hp⟩
    rw [hcx] at hj hp
    have := h2 j hj; simp [Ctx.p, Ctx.G] at hp; omega
  rw [if_neg h2]
  have hC : ECallAt F s τ := by
    refine ⟨ha, x, by rw [hcx]; exact hc, by rw [hcx]; exact h1, ?_⟩
    push Not at h2
    obtain ⟨j, hj, hp⟩ := h2
    exact ⟨j, by rw [hcx]; exact hj, by rw [hcx]; simpa [Ctx.p, Ctx.G] using hp⟩
  rw [if_pos hC, hcx]

variable (hr : ERunOK U h₀ P F s)
include hr

lemma evN_lt_n {τ : ℕ} (hC : ECallAt F s τ) :
    ∀ α ≤ (ectxAt F s τ).nadm F, evN (ectxAt F s τ) F ((ectxAt F s τ).esq F α) < n := by
  obtain ⟨x, hc, hF, hcall⟩ := ecallAt_data hr hC
  have hcO := ctxOK_of_frame hr.hU hF hc
  intro α hα
  have h1 := evN_le_card hr.hU hF hc hr.ag.1 hcall hα
  have h2 := card_S hcO (ci_esq hr.hU hF hc hcall α hα).bi.inS
  omega

/-- Per call: admissions `≤ n + 9 · events`. -/
lemma adm_le_events {τ : ℕ} (hC : ECallAt F s τ) :
    (evCnt (ectxAt F s τ) F F.adm St.init).2 ≤ n + 9 * (evCnt (ectxAt F s τ) F F.adm St.init).1 := by
  obtain ⟨x, hc, hF, hcall⟩ := ecallAt_data hr hC
  set c := ectxAt F s τ
  have h1 := nadm_le_events hr.hU hF hc hr.ag.1 hcall
  rw [evCnt_eq, Prod.fst_sum, Prod.snd_sum]
  have hle := nadm_le c F
  have hnd : c.nadm F = admCnt c F F.adm St.init := rfl
  have hA0 : ∑ α ∈ range (min (admCnt c F F.adm St.init + 1) F.adm), (selCnt c F (esqFrom c F St.init α)).2 ≤
      ∑ α ∈ range (min (admCnt c F F.adm St.init + 1) F.adm), 1 := sum_le_sum fun α _ => by
    simp only [selCnt, admN]; split_ifs <;> (try split) <;> omega
  have hA : ∑ α ∈ range (min (admCnt c F F.adm St.init + 1) F.adm), (selCnt c F (esqFrom c F St.init α)).2 ≤
      c.nadm F + 1 := by
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at hA0; omega
  have hE : ∑ α ∈ range (c.nadm F), evN c F (c.esq F α) ≤
      ∑ α ∈ range (min (admCnt c F F.adm St.init + 1) F.adm), (selCnt c F (esqFrom c F St.init α)).1 :=
    sum_le_sum_of_subset (fun α hα => by simp only [mem_range] at hα ⊢; unfold Ctx.nadm at hα hle; omega)
  omega

/-- **Events and admissions of the run** are bounded by the events `ERs` before `B = Phi + 1`. -/
theorem loopEvCnt_le_ERs (fuel : ℕ) :
    (loopEvCnt F fuel s.E s.h).1 ≤ (ERs F s (Phi s.E s.h + 1)).card ∧
      (loopEvCnt F fuel s.E s.h).2 ≤ n * (Phi s.E s.h + 1) + 9 * (ERs F s (Phi s.E s.h + 1)).card := by
  classical
  set B := Phi s.E s.h + 1
  have hcard : (ERs F s B).card = ∑ τ ∈ range B, if ECallAt F s τ then (evCnt (ectxAt F s τ) F F.adm St.init).1
      else 0 := by
    unfold ERs
    rw [card_filter, sum_product]
    refine sum_congr rfl fun τ _ => ?_
    by_cases hC : ECallAt F s τ
    · simp only [hC, true_and, if_true]
      rw [← card_filter, card_events _ F (evN_lt_n hr hC)]
    · simp [hC]
  rw [loopEvCnt_eq_sum, Prod.fst_sum, Prod.snd_sum, hcard]
  set g : ℕ → ℕ × ℕ := fun τ => if ECallAt F s τ then evCnt (ectxAt F s τ) F F.adm St.init else 0 with hg
  have h1 : ∀ τ, (if EAlive F s τ then stepEvCnt F (etraj F s τ).E (etraj F s τ).h else 0) = g τ ∨
      ((if EAlive F s τ then stepEvCnt F (etraj F s τ).E (etraj F s τ).h else 0) = 0 ∧ g τ = 0) := fun τ => by
    by_cases ha : EAlive F s τ
    · left; rw [if_pos ha, stepEvCnt_eq ha]
    · right; refine ⟨if_neg ha, ?_⟩; simp only [hg]; rw [if_neg]; exact fun hC => ha hC.1
  have h2 : ∀ τ, B ≤ τ → g τ = 0 := fun τ hτ => by
    simp only [hg]; rw [if_neg]; intro hC; have := hr.alive_le hC.1; omega
  have key : ∀ (k : ℕ × ℕ → ℕ), k 0 = 0 →
      ∑ τ ∈ range fuel, k (if EAlive F s τ then stepEvCnt F (etraj F s τ).E (etraj F s τ).h else 0) ≤
        ∑ τ ∈ range B, k (g τ) := by
    intro k hk0
    calc _ ≤ ∑ τ ∈ range fuel, k (g τ) := sum_le_sum fun τ _ => by
            rcases h1 τ with e | ⟨e1, e2⟩
            · rw [e]
            · rw [e1, e2]
      _ ≤ ∑ τ ∈ range B, k (g τ) := by
        rw [← sum_filter_add_sum_filter_not (range fuel) (· < B)]
        have e : ∑ τ ∈ (range fuel).filter (fun τ => ¬ τ < B), k (g τ) = 0 :=
          sum_eq_zero fun τ hτ => by rw [h2 τ (by simp at hτ; omega), hk0]
        rw [e, add_zero]
        exact sum_le_sum_of_subset (fun τ hτ => by simp at hτ ⊢; omega)
  have k1 := key Prod.fst rfl
  have k2 := key Prod.snd rfl
  refine ⟨le_trans k1 (le_of_eq (sum_congr rfl fun τ _ => by simp only [hg]; split_ifs <;> rfl)), ?_⟩
  refine le_trans k2 ?_
  calc ∑ τ ∈ range B, (g τ).2 ≤ ∑ τ ∈ range B, (n + 9 * (if ECallAt F s τ then
        (evCnt (ectxAt F s τ) F F.adm St.init).1 else 0)) := sum_le_sum fun τ _ => by
          simp only [hg]; split_ifs with hC
          · exact adm_le_events hr hC
          · simp
    _ = n * B + 9 * ∑ τ ∈ range B, (if ECallAt F s τ then (evCnt (ectxAt F s τ) F F.adm St.init).1 else 0) := by
          rw [sum_add_distrib, ← mul_sum]; simp [mul_comm]

end RunEv

end QuiverMutation.SimpleDesc.Evict
