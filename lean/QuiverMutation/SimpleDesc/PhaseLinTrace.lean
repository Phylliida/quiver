import QuiverMutation.SimpleDesc.PhaseLinFlip
import QuiverMutation.SimpleDesc.PhaseLinCount
import QuiverMutation.SimpleDesc.PhaseCount

/-!
# LPB: the trace of a call with the pre-flip state (`LPB-PROOF.md` §1 (C1)–(C5), §9 "Run trace")

A new instance of the `ElemT` framework (`PhaseTGen.lean`) combining the counting invariant `TP`, legality of the
target (from the validity invariant `VP`), and the **end predicate with the pre-flip state** `LQ`: a call that
stops from the phase start `Ws` has a state `Wp ≥ Ws` (the total before the last operation) with `TP`, a legal
target, `Wp ≤ W` (nonnegative last operation), and if the call flips, the flip facts of Lemma 2.4 (`Flip`).

`call_trace_ok` / `call_trace_oof`: a call is a list of resets `Ws φ → Ws (φ+1)` (`TR`, legal ends, the exact
`phase` outcomes) followed by a stopping phase with `LQ` (or, out of phase fuel, `k` resets); its phase count is
`#resets + 1` (resp. `k`).
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset

variable {n : ℕ}

/-! ### Generic combination of outcome predicates -/

lemma TOk.imp {P P' R R' : Finset (Fin n) → Vec n → Prop} {Q Q' : Vec n → ℤ → Prop} {A : Finset (Fin n)}
    {o : PO n} (h : TOk P R Q A o) (hP : ∀ A W, P A W → P' A W) (hR : ∀ A W, R A W → R' A W)
    (hQ : ∀ W ε, Q W ε → Q' W ε) : TOk P' R' Q' A o := by
  cases o with
  | cont W => exact hP _ _ h
  | stop W ε => exact hQ _ _ h
  | reset W A' => exact hR _ _ h
  | rej => trivial
  | oof => exact h.elim

lemma TOk.and_pok {P P' R R' : Finset (Fin n) → Vec n → Prop} {Q Q' : Vec n → ℤ → Prop} {Rj : Prop}
    {A : Finset (Fin n)} {o : PO n} (h1 : TOk P R Q A o) (h2 : POk P' R' Q' Rj A o) :
    TOk (fun A W => P A W ∧ P' A W) (fun A W => R A W ∧ R' A W) (fun W ε => Q W ε ∧ o = .stop W ε) A o := by
  cases o with
  | cont W => exact ⟨h1, h2⟩
  | stop W ε => exact ⟨h1, rfl⟩
  | reset W A' => exact ⟨h1, h2⟩
  | rej => trivial
  | oof => exact h1.elim

/-! ### The predicates -/

/-- Phase invariant: `TP`, a legal target, and the phase start is at least `Ws`. -/
def LP (U Mt : Mat n) (c : Ctx n) (Ws W₀ : Vec n) (A : Finset (Fin n)) (W : Vec n) : Prop :=
  TP c W₀ A W ∧ Legal U Mt c.y W ∧ ∀ l, Ws l ≤ W₀ l

/-- Reset predicate: `TR` and a legal target at the end. -/
def LR (U Mt : Mat n) (c : Ctx n) (Ws W₀ : Vec n) (A : Finset (Fin n)) (W : Vec n) : Prop :=
  TR c W₀ A W ∧ Legal U Mt c.y W ∧ ∀ l, Ws l ≤ W₀ l

/-- **End predicate with the pre-flip state**: `QC`, and a state `Wp` before the last operation (phase start
`W₀ ≥ Ws`) with `TP`, a legal target, `Wp ≤ W`, and the flip facts if the call flips. -/
def LQ (U Mt : Mat n) (c : Ctx n) (Ws W : Vec n) (ε : ℤ) : Prop :=
  QC c W ε ∧ ∃ (W₀ : Vec n) (A : Finset (Fin n)) (Wp : Vec n), (∀ l, Ws l ≤ W₀ l) ∧ TP c W₀ A Wp ∧
    Legal U Mt c.y Wp ∧ (∀ l, Wp l ≤ W l) ∧ (ε = -1 → Flip c Wp W)

section Frame

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {P : Mat n} (hV : Valid U h₀ P) {Mt : Mat n}
  {c : Ctx n} (hF : FInv U h₀ c.E c.h Mt) {x : Fin n} (hc : choosePair c.E c.h = some (x, c.y))
include hU hF hc

omit hU hF hc in
lemma LP.vp (hcO : CtxOK c) {Ws W₀ W : Vec n} {A : Finset (Fin n)} (h : LP U Mt c Ws W₀ A W) :
    VP U Mt c W₀ A W := by
  obtain ⟨hT, hL, -⟩ := h
  refine ⟨hL, hT.big, hT.mono, hT.fired, hT.supp, hT.nonneg, hT.inS, ?_, hcO.Hpos⟩
  by_contra hne
  exact inS_ne_y hcO (hT.s0 c.y hne) rfl

include hV

/-- **The instance**: the elementary actions preserve `LP` and produce `LR`/`LQ`. -/
theorem elemT_lin {F : Fuel} (hcorr : 96 * n ^ 2 < F.corr) (Ws : Vec n) :
    ElemT c F (LP U Mt c Ws) (LR U Mt c Ws) (LQ U Mt c Ws) := by
  have hcO := ctxOK_of_frame hU hF hc
  have hT := elemT_tp hU hF hc hcorr (F := F)
  have hfire : ∀ W₀ A W i, LP U Mt c Ws W₀ A W → c.inS i → 0 < c.p W i →
      TOk (LP U Mt c Ws W₀) (LR U Mt c Ws W₀) (LQ U Mt c Ws) (insert i A) (c.chk (c.fire W i)) := by
    intro W₀ A W i hP hi hp
    refine ((hT.fire W₀ A W i hP.1 hi hp).and_pok (fire_valid hU hV hF hc (hP.vp hcO) hi hp)).imp
      (fun A' W' h => ⟨h.1, h.2.legal, hP.2.2⟩) (fun A' W' h => ⟨h.1, h.2.reset.legal, hP.2.2⟩)
      (fun W' ε h => ⟨h.1, W₀, A, W, hP.2.2, hP.1, hP.2.1, ?_, ?_⟩)
    · obtain ⟨rfl, -⟩ := chk_stop h.2
      intro l
      simp only [Ctx.fire, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ev, Pi.single_apply]
      split_ifs <;> omega
    · intro hε
      obtain ⟨rfl, hck⟩ := chk_stop h.2
      subst hε
      have hneg : c.ht (c.fire W i) < 0 := by
        rcases hcheck_stop hck with h | h
        · exact h.2.1
        · omega
      exact fire_flip hU hV hF hc (hP.vp hcO) hi hp hneg
  refine ⟨hfire, fun W₀ A W i hP hi hiA => ?_, fun W₀ A b W j hP hgi hj haff => ?_,
    fun W₀ A W hP hex => ?_, fun W₀ A W hP hne hpl hpsd => ⟨⟨hP.1, hne, hpl, hpsd⟩, hP.2.1, hP.2.2⟩⟩
  · have hiS := posList_inS hi
    exact hfire W₀ A W i hP hiS (lt_of_lt_of_le (posList_pos hi) (hP.1.p_mono hcO hiA hiS))
  · refine ((hT.aff W₀ A b W j hP.1 hgi hj haff).and_pok
      (aff_valid hU hV hF hc hgi.ok hj haff (hP.vp hcO) F.corr)).imp
      (fun A' W' h => ⟨⟨h.1.1, h.2.legal, hP.2.2⟩, h.1.2⟩) (fun A' W' h => ⟨h.1, h.2.reset.legal, hP.2.2⟩)
      (fun W' ε h => ?_)
    obtain ⟨hge, hfl⟩ := aff_flip hU hV hF hc (hP.vp hcO) hgi hj haff h.2
    exact ⟨h.1, W₀, A, W, hP.2.2, hP.1, hP.2.1, hge, hfl⟩
  · exact ⟨hT.stop W₀ A W hP.1 hex, W₀, A, W, hP.2.2, hP.1, hP.2.1, fun _ => le_rfl, by norm_num⟩

/-- Reset trace of a call. -/
structure CallTrace (U Mt : Mat n) (c : Ctx n) (F : Fuel) (W : Vec n) (N : ℕ) (Ws : ℕ → Vec n)
    (As : ℕ → Finset (Fin n)) : Prop where
  start : Ws 0 = W
  reset : ∀ φ < N, c.phase F (Ws φ) = .reset (Ws (φ + 1)) (As φ)
  tr : ∀ φ < N, TR c (Ws φ) (As φ) (Ws (φ + 1))
  legal : ∀ φ ≤ N, Legal U Mt c.y (Ws φ)

omit hU hV hF hc in
lemma CallTrace.cons {F : Fuel} {W W' : Vec n} {A : Finset (Fin n)} {N : ℕ} {Ws : ℕ → Vec n}
    {As : ℕ → Finset (Fin n)} (hph : c.phase F W = .reset W' A) (htr : TR c W A W') (hL : Legal U Mt c.y W)
    (h : CallTrace U Mt c F W' N Ws As) :
    CallTrace U Mt c F W (N + 1) (fun φ => Nat.casesOn φ W Ws) (fun φ => Nat.casesOn φ A As) := by
  refine ⟨rfl, fun φ hφ => ?_, fun φ hφ => ?_, fun φ hφ => ?_⟩
  · rcases φ with _ | φ
    · simp only; rw [h.start]; exact hph
    · exact h.reset φ (by omega)
  · rcases φ with _ | φ
    · simp only; rw [h.start]; exact htr
    · exact h.tr φ (by omega)
  · rcases φ with _ | φ
    · exact hL
    · exact h.legal φ (by omega)

/-- **A finished call**: resets, then a stopping phase with the pre-flip end predicate; `#phases = #resets + 1`. -/
theorem call_trace_ok {F : Fuel} (hcorr : 96 * n ^ 2 < F.corr) (hFu : FuelOK F n) :
    ∀ (k : ℕ) (W W' : Vec n) (ε : ℤ), TP c W ∅ W → Legal U Mt c.y W → c.callLoop F k W = .ok W' ε →
      ∃ N Ws As, CallTrace U Mt c F W N Ws As ∧ N < k ∧ c.phase F (Ws N) = .stop W' ε ∧
        LQ U Mt c (Ws N) W' ε ∧ c.callCnt F k W = N + 1
  | 0, W, W', ε, _, _, h => by simp [Ctx.callLoop] at h
  | k + 1, W, W', ε, hT, hL, h => by
    have hcO := ctxOK_of_frame hU hF hc
    obtain ⟨A, hA⟩ := phase_tok hcO (elemT_lin hU hV hF hc hcorr W) hFu (W := W) ⟨hT, hL, fun _ => le_rfl⟩
    unfold Ctx.callLoop at h
    rcases hph : c.phase F W with W₁ | ⟨W₁, ε₁⟩ | ⟨W₁, A₁⟩ | _ | _ <;> rw [hph] at h hA
    · exact absurd hph (phase_ne_cont c F W W₁)
    · simp only [Ctx.CO.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨0, fun _ => W, fun _ => ∅, ⟨rfl, fun φ hφ => absurd hφ (Nat.not_lt_zero _),
        fun φ hφ => absurd hφ (Nat.not_lt_zero _), fun _ _ => hL⟩, by omega, hph, hA, ?_⟩
      simp [Ctx.callCnt, hph]
    · obtain ⟨htr, hL₁, -⟩ := hA
      obtain ⟨N, Ws, As, hct, hN, hst, hq, hcnt⟩ :=
        call_trace_ok hcorr hFu k W₁ W' ε htr.reset hL₁ h
      refine ⟨N + 1, _, _, hct.cons hph htr hL, by omega, hst, hq, ?_⟩
      simp only [Ctx.callCnt, hph, hcnt]
    · simp at h
    · exact hA.elim

/-- **A call out of phase fuel**: `k` resets; `#phases = k`. -/
theorem call_trace_oof {F : Fuel} (hcorr : 96 * n ^ 2 < F.corr) (hFu : FuelOK F n) :
    ∀ (k : ℕ) (W : Vec n), TP c W ∅ W → Legal U Mt c.y W → c.callLoop F k W = .oof →
      ∃ Ws As, CallTrace U Mt c F W k Ws As ∧ c.callCnt F k W = k
  | 0, W, _, hL, _ => ⟨fun _ => W, fun _ => ∅, ⟨rfl, fun φ hφ => absurd hφ (Nat.not_lt_zero _),
      fun φ hφ => absurd hφ (Nat.not_lt_zero _), fun _ _ => hL⟩, rfl⟩
  | k + 1, W, hT, hL, h => by
    have hcO := ctxOK_of_frame hU hF hc
    obtain ⟨A, hA⟩ := phase_tok hcO (elemT_lin hU hV hF hc hcorr W) hFu (W := W) ⟨hT, hL, fun _ => le_rfl⟩
    unfold Ctx.callLoop at h
    rcases hph : c.phase F W with W₁ | ⟨W₁, ε₁⟩ | ⟨W₁, A₁⟩ | _ | _ <;> rw [hph] at h hA
    · simp at h
    · simp at h
    · obtain ⟨htr, hL₁, -⟩ := hA
      obtain ⟨Ws, As, hct, hcnt⟩ := call_trace_oof hcorr hFu k W₁ htr.reset hL₁ h
      refine ⟨_, _, hct.cons hph htr hL, ?_⟩
      simp only [Ctx.callCnt, hph, hcnt]
    · simp at h
    · exact hA.elim

end Frame

end QuiverMutation.SimpleDesc.Phase
