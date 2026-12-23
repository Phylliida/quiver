import QuiverMutation.SimpleDesc.PhaseCostKRule
import QuiverMutation.SimpleDesc.PhaseOuter
import QuiverMutation.SimpleDesc.PhaseLinCount

/-!
# Lifting a phase-level equality to the whole run

`PhaseAgrees ph F`: the phase function `ph` agrees with `Ctx.phase F` at every phase start of a call of a run on
an input with unit diagonal (frame invariant `FInv`, chosen pair, counting invariant `TP c W ∅ W`). Then the generic
outer machinery with `ph` is PHASE: `descendPhG_eq` (`= descendPh`) and `descendPhLRunG_eq` (`= descendPhLRun`).
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix

variable {n : ℕ}

/-- `ph` agrees with `phase F` at the phase starts of calls on inputs with unit diagonal. -/
def PhaseAgrees (ph : Ctx n → Vec n → PO n) (F : Fuel) : Prop :=
  ∀ (U : Mat n) (h₀ : Vec n) (Mt : Mat n) (c : Ctx n) (x : Fin n), (∀ i, U i i = 1) → FInv U h₀ c.E c.h Mt →
    choosePair c.E c.h = some (x, c.y) → ∀ W, TP c W ∅ W → ph c W = c.phase F W

section Lift

variable {ph : Ctx n → Vec n → PO n} {F : Fuel} (hA : PhaseAgrees ph F) (hFu : FuelOK F n)
  (hcorr : 96 * n ^ 2 < F.corr) {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n}
include hA hFu hcorr hU

lemma callLoopG_eq {Mt : Mat n} {c : Ctx n} {x : Fin n} (hF : FInv U h₀ c.E c.h Mt)
    (hc : choosePair c.E c.h = some (x, c.y)) :
    ∀ (k : ℕ) (W : Vec n), TP c W ∅ W → callLoopG ph c k W = c.callLoop F k W
  | 0, _, _ => rfl
  | k + 1, W, hW => by
    have hE := elemT_tp hU hF hc hcorr
    have hcO := ctxOK_of_frame hU hF hc
    obtain ⟨A, hA'⟩ := phase_tok hcO hE hFu hW
    simp only [callLoopG, Ctx.callLoop, hA U h₀ Mt c x hU hF hc W hW]
    rcases hph : c.phase F W with W' | ⟨W', ε⟩ | ⟨W', A'⟩ | _ | _
    · rfl
    · rfl
    · rw [hph] at hA'
      exact callLoopG_eq hF hc k W' (TR.reset hA')
    · rfl
    · rfl

lemma callLoopLG_eq {Mt : Mat n} {c : Ctx n} {x : Fin n} (hF : FInv U h₀ c.E c.h Mt)
    (hc : choosePair c.E c.h = some (x, c.y)) :
    ∀ (k N : ℕ) (W : Vec n), TP c W ∅ W → callLoopLG ph c k N W = c.callLoopL F k N W
  | 0, _, _, _ => rfl
  | _ + 1, 0, _, _ => rfl
  | k + 1, N + 1, W, hW => by
    have hE := elemT_tp hU hF hc hcorr
    have hcO := ctxOK_of_frame hU hF hc
    obtain ⟨A, hA'⟩ := phase_tok hcO hE hFu hW
    simp only [callLoopLG, Ctx.callLoopL, hA U h₀ Mt c x hU hF hc W hW]
    rcases hph : c.phase F W with W' | ⟨W', ε⟩ | ⟨W', A'⟩ | _ | _
    · rfl
    · rfl
    · rw [hph] at hA'
      simp only [callLoopLG_eq hF hc k N W' (TR.reset hA')]
    · rfl
    · rfl

lemma call_start {E : Mat n} {h : Vec n} {Mt : Mat n} (hF : FInv U h₀ E h Mt) {x y : Fin n}
    (hc : choosePair E h = some (x, y)) (hclose : ¬ ∀ j, (⟨E, h, y⟩ : Ctx n).inS j → symA E y j ≤ 0) :
    TP (⟨E, h, y⟩ : Ctx n) 0 ∅ 0 := by
  have hcO : CtxOK (⟨E, h, y⟩ : Ctx n) := ctxOK_of_frame (c := ⟨E, h, y⟩) hU hF hc
  push Not at hclose
  obtain ⟨j₀, hj₀S, hj₀p⟩ := hclose
  exact tp_start hcO ⟨j₀, hj₀S, by simpa [Ctx.p, Ctx.G] using hj₀p⟩

lemma stepPhG_eq {E : Mat n} {h : Vec n} {Mt : Mat n} (hF : FInv U h₀ E h Mt) :
    stepPhG ph F E h = stepPh F E h := by
  unfold stepPhG stepPh
  rcases hc : choosePair E h with _ | ⟨x, y⟩
  · rfl
  · simp only
    by_cases h1 : h x = h y
    · simp only [if_pos h1]
    · by_cases h2 : ∀ j, (⟨E, h, y⟩ : Ctx n).inS j → symA E y j ≤ 0
      · simp only [if_neg h1, if_pos h2]
      · simp only [if_neg h1, if_neg h2]
        rw [callLoopG_eq hA hFu hcorr hU (c := ⟨E, h, y⟩) hF hc F.phases 0 (call_start hA hFu hcorr hU hF hc h2)]
        rcases (⟨E, h, y⟩ : Ctx n).callLoop F F.phases 0 with ⟨W, ε⟩ | _ | _ <;> rfl

lemma loopPhG_eq : ∀ (f : ℕ) (E : Mat n) (h : Vec n) (Mt : Mat n), FInv U h₀ E h Mt →
    loopPhG ph F f E h = loopPh F f E h
  | 0, _, _, _, _ => rfl
  | f + 1, E, h, Mt, hF => by
    simp only [loopPhG, loopPh, stepPhG_eq hA hFu hcorr hU hF]
    rcases hs : stepPh F E h with _ | _ | M | _
    · rfl
    · rfl
    · exact loopPhG_eq f _ _ _ (stepPh_frame hU hF hs)
    · rfl

/-- **Lifting**: if `ph` agrees with `phase` at phase starts, the run with `ph` is PHASE. -/
theorem descendPhG_eq (fuel : ℕ) : descendPhG ph F U h₀ fuel = descendPh F U h₀ fuel := by
  unfold descendPhG descendPh
  split_ifs with hz
  · rfl
  · have h0 : ∀ j, h₀ j ≠ 0 := by
      intro j hj
      apply hz
      simp only [List.any_eq_true, List.mem_finRange, decide_eq_true_eq, true_and]
      exact ⟨j, hj⟩
    exact loopPhG_eq hA hFu hcorr hU fuel _ _ _ (finv_init hU h0)

lemma stepPhLG_eq {E : Mat n} {h : Vec n} {Mt : Mat n} (hF : FInv U h₀ E h Mt) (N : ℕ) :
    stepPhLG ph F E h N = stepPhL F E h N := by
  unfold stepPhLG stepPhL
  rcases hc : choosePair E h with _ | ⟨x, y⟩
  · rfl
  · simp only
    by_cases h1 : h x = h y
    · simp only [if_pos h1]
    · by_cases h2 : ∀ j, (⟨E, h, y⟩ : Ctx n).inS j → symA E y j ≤ 0
      · simp only [if_neg h1, if_pos h2]
      · simp only [if_neg h1, if_neg h2]
        rw [callLoopLG_eq hA hFu hcorr hU (c := ⟨E, h, y⟩) hF hc F.phases N 0
          (call_start hA hFu hcorr hU hF hc h2)]
        rcases (⟨E, h, y⟩ : Ctx n).callLoopL F F.phases N 0 with ⟨⟨W, ε⟩ | _ | _, m⟩ <;> rfl

lemma loopPhLG_eq : ∀ (f : ℕ) (E : Mat n) (h : Vec n) (Mt : Mat n) (N : ℕ), FInv U h₀ E h Mt →
    loopPhLG ph F f E h N = loopPhL F f E h N
  | 0, _, _, _, _, _ => rfl
  | f + 1, E, h, Mt, N, hF => by
    simp only [loopPhLG, loopPhL, stepPhLG_eq hA hFu hcorr hU hF N]
    rcases hs : stepPhL F E h N with ⟨_ | _ | M | _, m⟩
    · rfl
    · rfl
    · have hs' : stepPh F E h = .next M := by
        rw [stepPhL_eq] at hs
        split_ifs at hs with hle
        · simp only [Prod.mk.injEq] at hs; exact hs.1
        · simp at hs
      simp only
      rw [loopPhLG_eq f _ _ _ (N - m) (stepPh_frame hU hF hs')]
    · rfl

/-- **Lifting with a phase budget.** -/
theorem descendPhLRunG_eq (fuel N : ℕ) : descendPhLRunG ph F U h₀ fuel N = descendPhLRun F U h₀ fuel N := by
  unfold descendPhLRunG descendPhLRun
  split_ifs with hz
  · rfl
  · have h0 : ∀ j, h₀ j ≠ 0 := by
      intro j hj
      apply hz
      simp only [List.any_eq_true, List.mem_finRange, decide_eq_true_eq, true_and]
      exact ⟨j, hj⟩
    exact loopPhLG_eq hA hFu hcorr hU fuel _ _ _ N (finv_init hU h0)

end Lift

end QuiverMutation.SimpleDesc.Phase
