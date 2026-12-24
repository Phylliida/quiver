import QuiverMutation.SimpleDesc.EvictBitsOuter
import QuiverMutation.SimpleDesc.EvictBitsFold
import QuiverMutation.SimpleDesc.EvictTrace
import QuiverMutation.SimpleDesc.EvictCostWRep

/-!
# LEVICT bit sizes, part 3: inside a call (`LEVICT-PROOF.md` §8.2 "Bit lengths", §2 Lemma 2.3, §3)

`U_call ≥ 0` and `Σ_l U_{call,l} h_l < 3H₀/2` up to the last operation of a call: every total at which an operation
of a call starts has passed its last height check, so it is a state `StP` (`W ≥ 0`, `31H < 32 h(W)`, hence
`32‖W‖₁ < H`, `CtxK.stp`). Here:

* `CI.stp`: the selection states (`c.esq F α`, `ci_esq`) are states; `esq_R_le`: residence totals `0 ≤ R ≤ W`;
* `sel_sit`: at a selection state with a positive label, the entrant `x` is a positive label of `S`, a finished
  pruning gives residents `A ⊆ s.A` whose occupied set `insert x A` has a stabilized growth vector (`GI`), and the
  entrant's firing, if its height check continues, is a state (the start of step 5);
* **PD bulk evaluation** (`pdEvR`, the positive play without checks): on a positive definite block the off-diagonal
  entries are `0` or `−1` (`pd_G_le`: `|G_lm| ≤ 2`, from `Q(e_l + e_m) ≥ 2`), so `CorrReach.bound` applies, and a
  positive play has `≤ 4|C|²` firings (`corrReach_len`, via `playLt_pd`): `CtxK.pdBulk`;
* **worklist replay** (`pdRepW` = `repLoop`): its totals are reached by positive firings whose height check
  continued (`RepR`), hence states (`RepR.stp`); `repLoop_reach`: a `cont` result is such a total, a `stop` result
  is a firing from one.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase

variable {n : ℕ}

/-! ### Positive definite blocks -/

/-- **Entries of a positive definite block**: `|G_lm| ≤ 2` on `C` (diagonal `2`; off-diagonal `≤ 0` and `≥ −1`
since `Q(e_l + e_m) = 4 + 2G_lm ≥ 2`). -/
lemma pd_G_le {c : Ctx n} {C : Finset (Fin n)} (hG : UGFinite.GCM (GJ c C)) (hpd : UGFinite.PosDefZ (GJ c C))
    {l m : Fin n} (hl : l ∈ C) (hm : m ∈ C) : |c.G l m| ≤ 2 := by
  by_cases hlm : l = m
  · subst hlm
    have := hG.diag ⟨l, hl⟩
    simp only [GJ] at this
    rw [this]; norm_num
  · have hne' : (⟨l, hl⟩ : C) ≠ ⟨m, hm⟩ := fun e => hlm (congrArg Subtype.val e)
    have hoff := hG.off _ _ hne'
    simp only [GJ] at hoff
    have hne : UGFinite.e (⟨l, hl⟩ : C) + UGFinite.e ⟨m, hm⟩ ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨l, hl⟩
      simp [UGFinite.e, Pi.single_apply, hne'] at this
    have h2 := UGFinite.two_le_Q hG hpd hne
    rw [UGFinite.Q_add_self hG, UGFinite.Q_e_e hG, UGFinite.Q_e_e hG, UGFinite.Q_e_left] at h2
    have hs : ∑ k : C, GJ c C ⟨l, hl⟩ k * UGFinite.e (⟨m, hm⟩ : C) k = c.G l m := by
      rw [sum_eq_single (⟨m, hm⟩ : C)]
      · simp [UGFinite.e, GJ]
      · intro k _ hk; simp [UGFinite.e, Pi.single_apply, hk]
      · simp
    rw [hs] at h2
    rw [abs_of_nonpos hoff]; omega

/-- Appending a positive firing to a positive play. -/
lemma pplay_snoc {c : Ctx n} {C : Finset (Fin n)} {l : Fin n} : ∀ (ks : List (Fin n)) (W W1 : Vec n),
    PPlay c C W ks W1 → l ∈ C → 0 < c.p W1 l → PPlay c C W (ks ++ [l]) (c.fire W1 l)
  | [], W, W1, h, hl, hp => by
    have e : W1 = W := h
    subst e
    exact ⟨hl, hp, rfl⟩
  | k :: ks, W, W1, ⟨hk, hpk, h⟩, hl, hp => ⟨hk, hpk, pplay_snoc ks _ W1 h hl hp⟩

/-- The states of `corrLoop` are reached by positive plays. -/
lemma corrReach_pplay {c : Ctx n} {J : Finset (Fin n)} {W₀ : Vec n} {i : ℕ} {W : Vec n}
    (h : CorrReach c J W₀ i W) : ∃ ks : List (Fin n), ks.length = i ∧ PPlay c J W₀ ks W := by
  induction h with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ _ hl hp ih =>
    obtain ⟨ks, hk, hP⟩ := ih
    exact ⟨ks ++ [_], by simp [hk], pplay_snoc ks _ _ hP hl hp⟩

/-- **Lemma 2.1**: a positive play on a positive definite block has `≤ 4|C|²` firings. -/
lemma corrReach_len {c : Ctx n} {C : Finset (Fin n)} (hG : UGFinite.GCM (GJ c C)) (hpd : UGFinite.PosDefZ (GJ c C))
    {W₀ : Vec n} {i : ℕ} {W : Vec n} (h : CorrReach c C W₀ i W) : i ≤ 4 * C.card ^ 2 := by
  obtain ⟨ks, hk, hP⟩ := corrReach_pplay h
  have := playLt_pd hG hpd W₀ ks W hP
  omega

/-- **The PD bulk evaluation** (the positive play of `pdEvR` without checks) from a state: after `i ≤ 4|C|²`
firings, pairings on `C` are `≤ 13^i K²`, `1 + ‖W'‖₁ ≤ 2·13^i K²`, all pairings and the signed height
`≤ 2K·13^i K²`. -/
theorem CtxK.pdBulk {c : Ctx n} {K : ℤ} (hc : CtxK c K) {W₀ W : Vec n} {A : Finset (Fin n)} (hP : StP c W₀ A W)
    {C : Finset (Fin n)} (hG : UGFinite.GCM (GJ c C)) (hpd : UGFinite.PosDefZ (GJ c C)) {i : ℕ} {W' : Vec n}
    (hR : CorrReach c C W i W') :
    i ≤ 4 * C.card ^ 2 ∧ (∀ m ∈ C, |c.p W' m| ≤ 13 ^ i * K ^ 2) ∧ 1 + nrm W' ≤ 2 * 13 ^ i * K ^ 2 ∧
      (∀ m, |c.p W' m| ≤ 2 * K * 13 ^ i * K ^ 2) ∧ |c.ht W'| ≤ 2 * K * 13 ^ i * K ^ 2 := by
  obtain ⟨-, -, hn1, hp, -, -⟩ := hc.stp hP
  have hK := hc.two
  have hK0 : 0 ≤ K := by linarith
  have hK2 : (0 : ℤ) ≤ K ^ 2 := by positivity
  obtain ⟨h1, h2⟩ := CorrReach.bound (fun l hl m hm => le_trans (pd_G_le hG hpd hl hm) (by norm_num)) hK2
    (fun m _ => hp m) hR
  have h13 : (1 : ℤ) ≤ 13 ^ i := one_le_pow₀ (by norm_num)
  have hKK : K ≤ K ^ 2 := by nlinarith
  have hKi : K ^ 2 ≤ 13 ^ i * K ^ 2 := by nlinarith
  have hn : 1 + nrm W' ≤ 2 * 13 ^ i * K ^ 2 := by nlinarith
  refine ⟨corrReach_len hG hpd hR, h1, hn, fun m => ?_, ?_⟩
  · calc |c.p W' m| ≤ K * (1 + nrm W') := hc.p_le _ m
      _ ≤ K * (2 * 13 ^ i * K ^ 2) := mul_le_mul_of_nonneg_left hn hK0
      _ = 2 * K * 13 ^ i * K ^ 2 := by ring
  · calc |c.ht W'| ≤ K * (1 + nrm W') := hc.ht_le _
      _ ≤ K * (2 * 13 ^ i * K ^ 2) := mul_le_mul_of_nonneg_left hn hK0
      _ = 2 * K * 13 ^ i * K ^ 2 := by ring

/-! ### The worklist replay -/

/-- **The totals of the worklist replay** from `W₀`: reached by positive firings on `C` whose height check
continued. -/
inductive RepR (c : Ctx n) (C : Finset (Fin n)) (W₀ : Vec n) : Vec n → Prop
  | zero : RepR c C W₀ W₀
  | step {W : Vec n} {l : Fin n} : RepR c C W₀ W → l ∈ C → 0 < c.p W l →
      hcheck c.H (c.ht (c.fire W l)) = .cont → RepR c C W₀ (c.fire W l)

/-- Every total of the replay is a state. -/
lemma RepR.stp {c : Ctx n} {C : Finset (Fin n)} {W₀ V : Vec n} {A : Finset (Fin n)} (hP : StP c V A W₀)
    {W : Vec n} (h : RepR c C W₀ W) : StP c V A W := by
  induction h with
  | zero => exact hP
  | step _ _ hp hch ih => exact ⟨fun l => le_trans (ih.1 l) (fire_ge _ hp l), (hcheck_cont hch).2⟩

/-- **The results of the worklist replay**: from a replay total, a `cont` result is a replay total and a `stop`
result is a positive firing from a replay total (the final failing trial). -/
lemma repLoop_reach (c : Ctx n) (C : Finset (Fin n)) (W₀ : Vec n) : ∀ (k : ℕ) (W : Vec n) (Q : List (Fin n)),
    RepR c C W₀ W →
    (∀ W', repLoop c C k W Q = .cont W' → RepR c C W₀ W') ∧
    (∀ W' ε, repLoop c C k W Q = .stop W' ε →
      ∃ W1 l, RepR c C W₀ W1 ∧ l ∈ C ∧ 0 < c.p W1 l ∧ W' = c.fire W1 l)
  | _, W, [], hR => ⟨fun W' h => by simp only [repLoop, PO.cont.injEq] at h; exact h ▸ hR,
      fun W' ε h => by simp [repLoop] at h⟩
  | 0, W, _ :: _, _ => ⟨fun W' h => by simp [repLoop] at h, fun W' ε h => by simp [repLoop] at h⟩
  | k + 1, W, l :: Q, hR => by
    simp only [repLoop]
    split_ifs with hl
    · unfold Ctx.chk
      rcases hh : hcheck c.H (c.ht (c.fire W l)) with _ | ε' | _ <;> simp only [PO.bind]
      · exact repLoop_reach c C W₀ k _ _ (hR.step hl.1 hl.2 hh)
      · refine ⟨fun W' h => by simp at h, fun W' ε h => ?_⟩
        simp only [PO.stop.injEq] at h
        exact ⟨W, l, hR, hl.1, hl.2, h.1.symm⟩
      · exact ⟨fun W' h => by simp at h, fun W' ε h => by simp at h⟩
    · exact repLoop_reach c C W₀ k W Q hR

/-! ### Selection states -/

/-- The selection states of a call are states. -/
lemma CI.stp {U Mt : Mat n} {c : Ctx n} {s : St n} (hI : CI U Mt c s) (V : Vec n) (A : Finset (Fin n)) :
    StP c V A s.W := ⟨hI.bi.nonneg, hI.bi.big⟩

section Frame

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hF : FInv U h₀ c.E c.h Mt) {x₀ : Fin n} (hc : choosePair c.E c.h = some (x₀, c.y))
include hU hF hc

/-- **The start of step 5** at a selection state with a positive label: the entrant is a positive label of `S`; a
finished pruning gives residents `A ⊆ s.A` with a stabilized growth vector `b` of `insert x A`; and if the entrant's
firing passes its height check, the fired total is a state. -/
lemma sel_sit (F : EvFuel) {s : St n} (hI : CI U Mt c s) (hex : ¬ ∀ j, c.inS j → c.p s.W j ≤ 0)
    {A : Finset (Fin n)} {b : Vec n} {evs : List (Finset (Fin n))}
    (hp : prune c F (entOf c s) F.prune s.A = .ok A b evs) :
    c.inS (entOf c s) ∧ 0 < c.p s.W (entOf c s) ∧ A ⊆ s.A ∧ GI c (insert (entOf c s) A) b ∧
      entOf c s ∈ insert (entOf c s) A ∧
      (hcheck c.H (c.ht (c.fire s.W (entOf c s))) = .cont → ∀ (V : Vec n) (B : Finset (Fin n)),
        StP c V B (c.fire s.W (entOf c s))) := by
  have hcO := ctxOK_of_frame hU hF hc
  obtain ⟨hxS, hpx⟩ := entrant_spec c s.A (snapOf c s) (srvOf s) s.W hex
  obtain ⟨hAs, hgi⟩ := prune_ok hcO F hxS F.prune s.A hI.bi.inS A b evs hp
  refine ⟨hxS, hpx, hAs, hgi, mem_insert_self _ _, fun hch V B =>
    ⟨fun l => le_trans (hI.bi.nonneg l) (fire_ge _ hpx l), (hcheck_cont hch).2⟩⟩

variable {F : EvFuel} (hcall : ∃ j, c.inS j ∧ 0 < c.p 0 j)
include hcall

/-- **Residence totals** at the selection states: `0 ≤ R ≤ W`. -/
lemma esq_R_le : ∀ α ≤ c.nadm F, ∀ l, 0 ≤ (c.esq F α).R l ∧ (c.esq F α).R l ≤ (c.esq F α).W l
  | 0, _, l => by simp [esq_zero, St.init]
  | α + 1, h, l => by
    refine ⟨esq_R_nonneg hU hF hc hcall h l, ?_⟩
    obtain ⟨-, -, -, -, ⟨A', b, evs, -, -, -, -, hR, -⟩, hmono, -, -, -⟩ :=
      step_at hU hF hc (F := F) hcall (by omega : α < c.nadm F)
    have ih := (esq_R_le α (by omega : α ≤ c.nadm F) l).2
    have h0 := (ci_esq hU hF hc (F := F) hcall α (by omega)).bi.nonneg l
    have h1 := (ci_esq hU hF hc hcall (α + 1) h).bi.nonneg l
    have hm := hmono l
    rw [hR]
    unfold newR
    split_ifs <;> omega

end Frame

end QuiverMutation.SimpleDesc.Evict
