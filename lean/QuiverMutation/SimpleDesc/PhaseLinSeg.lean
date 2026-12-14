import QuiverMutation.SimpleDesc.PhaseLinPay

/-!
# LPB: slot drops and the bookkeeping of a slot along drop-free windows (`LPB-PROOF.md` §6, Lemma 6.3)

* `LDrop F s ℓ σ`: write `σ` changes the column of slot `ℓ` and lowers its height to `≤ 31/32`;
* `write_l`: a write either is a call on `ℓ` (written column `ε(e_ℓ − W)`, a drop if `ε = −1`), or leaves `x_ℓ`
  unchanged, or is an `ℓ`-drop (close-pair moves on `ℓ`);
* `cum`/`mom`: cumulative subtraction of the calls on `ℓ`; `window_le`/`window_ge`: along a drop-free window the
  change of a linear functional of the tracked vector is controlled by `Δmom` with weights on `S`.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset UGCharge

variable {n : ℕ}

/-- The total subtraction `W` written by a call (`0` if it does not end). -/
def Ctx.wend (c : Ctx n) (F : Fuel) : Vec n :=
  match c.callLoop F F.phases 0 with
  | .ok W _ => W
  | _ => 0

section Seg

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : Fuel} {s : OSt n}

/-- A call on `ℓ` at `σ` that writes. -/
def CallW (F : Fuel) (s : OSt n) (ℓ : Fin n) (σ : ℕ) : Prop :=
  CallAt F s σ ∧ (ctxAt F s σ).y = ℓ ∧ IsNext F (traj F s σ)

/-- An `ℓ`-drop at write `σ`. -/
def LDrop (F : Fuel) (s : OSt n) (ℓ : Fin n) (σ : ℕ) : Prop :=
  col (traj F s (σ + 1)).Mt ℓ ≠ col (traj F s σ).Mt ℓ ∧ 32 * (traj F s (σ + 1)).h ℓ ≤ 31 * (traj F s σ).h ℓ

variable (hr : RunOK U h₀ P F s)
include hr

/-- Phase starts of a call: nonnegative, supported on `S`, nondecreasing. -/
lemma ws_facts {σ : ℕ} (hC : CallAt F s σ) :
    (∀ φ ≤ (ctxAt F s σ).nres F, ∀ l, 0 ≤ (ctxAt F s σ).wsq F φ l) ∧
    (∀ φ ≤ (ctxAt F s σ).nres F, ∀ l, (ctxAt F s σ).wsq F φ l ≠ 0 → (ctxAt F s σ).inS l) ∧
    (∀ φ₁ φ₂, φ₁ ≤ φ₂ → φ₂ ≤ (ctxAt F s σ).nres F → ∀ l, (ctxAt F s σ).wsq F φ₁ l ≤ (ctxAt F s σ).wsq F φ₂ l) := by
  obtain ⟨x, hc, hF, ct, -⟩ := callAt_data hr hC
  have hmono : ∀ φ₁ φ₂, φ₁ ≤ φ₂ → φ₂ ≤ (ctxAt F s σ).nres F → ∀ l,
      (ctxAt F s σ).wsq F φ₁ l ≤ (ctxAt F s σ).wsq F φ₂ l := by
    intro φ₁ φ₂ h12
    induction φ₂, h12 using Nat.le_induction with
    | base => intro _ _; exact le_rfl
    | succ φ _ ih => intro hN l; exact le_trans (ih (by omega) l) ((ct.tr φ (by omega)).1.mono l)
  refine ⟨fun φ hφ l => ?_, fun φ hφ l hl => trace_supp ct φ hφ l hl, hmono⟩
  have := hmono 0 φ (Nat.zero_le _) hφ l
  rwa [show (ctxAt F s σ).wsq F 0 = 0 from rfl] at this

/-- The written subtraction of a call that writes: `ok (wend) ε`, `wend ≥ Ws N ≥ 0`, supported on `S`, `QC`. -/
lemma wend_facts {σ : ℕ} (hC : CallAt F s σ) (hN : IsNext F (traj F s σ)) :
    ∃ ε, (ctxAt F s σ).callLoop F F.phases 0 = .ok ((ctxAt F s σ).wend F) ε ∧
      (traj F s (σ + 1)).Mt = (traj F s σ).Mt * colOp (ctxAt F s σ).y (ε • (ev (ctxAt F s σ).y - (ctxAt F s σ).wend F)) ∧
      (∀ l, (ctxAt F s σ).wsq F ((ctxAt F s σ).nres F) l ≤ (ctxAt F s σ).wend F l) ∧
      QC (ctxAt F s σ) ((ctxAt F s σ).wend F) ε := by
  obtain ⟨M, hM⟩ := hN
  obtain ⟨W, ε, hW, rfl⟩ := callAt_next hC hM
  have hwe : (ctxAt F s σ).wend F = W := by unfold Ctx.wend; rw [hW]
  obtain ⟨x, hc, hF, ct, hok⟩ := callAt_data hr hC
  obtain ⟨-, hq⟩ := hok W ε hW
  obtain ⟨hQC, W₀, A, Wp, hNW₀, hTp, -, hpW, -⟩ := hq
  rw [hwe]
  refine ⟨ε, hW, ?_, fun l => le_trans (hNW₀ l) (le_trans (hTp.mono l) (hpW l)), hQC⟩
  show (ostep F (traj F s σ)).Mt = _; unfold ostep; rw [hM]

/-- **The kinds of a write for slot `ℓ`**: a call on `ℓ` (writing `ε (e_ℓ − wend)`, an `ℓ`-drop if `ε = −1`),
or `x_ℓ` unchanged, or an `ℓ`-drop. -/
lemma write_l {σ : ℕ} (hal : Alive F s σ) (hN : IsNext F (traj F s σ)) (ℓ : Fin n) :
    (CallW F s ℓ σ ∧ ∃ ε, (ε = 1 ∨ ε = -1) ∧
      col (traj F s (σ + 1)).Mt ℓ = ε • ((traj F s σ).Mt *ᵥ (ev ℓ - (ctxAt F s σ).wend F)) ∧
      (ε = -1 → LDrop F s ℓ σ)) ∨
    (¬ CallW F s ℓ σ ∧ (col (traj F s (σ + 1)).Mt ℓ = col (traj F s σ).Mt ℓ ∨ LDrop F s ℓ σ)) := by
  obtain ⟨M, hM⟩ := hN
  have hMt : (traj F s (σ + 1)).Mt = (traj F s σ).Mt * M := by
    show (ostep F (traj F s σ)).Mt = _; unfold ostep; rw [hM]
  obtain ⟨x, y, hc, hne, hcase⟩ := step_cases hM
  have hcy : ctxAt F s σ = ⟨(traj F s σ).E, (traj F s σ).h, y⟩ := by simp only [ctxAt, hc]; rfl
  have hxy := choosePair_ne hc
  have hlt : (traj F s σ).h x < (traj F s σ).h y := by
    rcases (choosePair_spec hc).2.1 with h1 | h1
    · exact h1
    · exact absurd h1.1 hne
  have hxyp := (choosePair_spec hc).1
  have hpos := (hr.finv σ).pos
  have hh := h_colAt hr σ
  have hh1 := h_colAt hr (σ + 1)
  have hsym : ∀ a c, symA (traj F s σ).E a c = symA (traj F s σ).E c a := fun a c => by simp [symA, add_comm]
  set Mt := (traj F s σ).Mt with hMtdef
  rcases hcase with ⟨hcall, W, ε, hW, rfl⟩ | ⟨hclose, h1, rfl⟩ | ⟨hclose, h2, rfl⟩
  · have hC : CallAt F s σ := ⟨hal, x, by rw [hcy]; exact hc, by rw [hcy]; exact hne, by rw [hcy]; exact hcall⟩
    by_cases hy : y = ℓ
    · subst hy
      have hCW : CallW F s y σ := ⟨hC, by rw [hcy], ⟨_, hM⟩⟩
      obtain ⟨ε', hW', hMt', -, hQC⟩ := wend_facts hr hC ⟨_, hM⟩
      rw [hcy] at hW'
      rw [hW] at hW'
      simp only [Ctx.CO.ok.injEq] at hW'
      obtain ⟨hWe, rfl⟩ := hW'
      have hwe : (ctxAt F s σ).wend F = W := by rw [hcy]; exact hWe.symm
      have hcol : col (traj F s (σ + 1)).Mt y = ε • (Mt *ᵥ (ev y - (ctxAt F s σ).wend F)) := by
        rw [hMt, col_colOp_mul, if_pos rfl, mulVec_smul, hwe]
      rw [hcy] at hQC
      rw [← hWe] at hQC
      obtain ⟨-, -, hq⟩ := hQC
      have hε : ε = 1 ∨ ε = -1 := by
        rcases hq with h | h | h
        · exact Or.inr h.1
        · exact Or.inl h.1
        · exact Or.inl h.1
      refine Or.inl ⟨hCW, ε, hε, hcol, fun he => ?_⟩
      subst he
      rcases hq with ⟨-, hneg, hhalf⟩ | ⟨h, -⟩ | ⟨h, -⟩
      swap; · norm_num at h
      swap; · norm_num at h
      have hht : (traj F s (σ + 1)).h y = -(⟨(traj F s σ).E, (traj F s σ).h, y⟩ : Ctx n).ht W := by
        rw [← hh1, hcol, hwe, neg_one_smul, dotProduct_neg, dotProduct_mulVec, ← (hr.finv σ).hh]
        simp [Ctx.ht, dotProduct_sub, ev]
      have hH : 0 < (⟨(traj F s σ).E, (traj F s σ).h, y⟩ : Ctx n).H := hpos y
      simp only [Ctx.H] at hhalf hH
      refine ⟨fun e => ?_, ?_⟩
      · have h3 : (traj F s (σ + 1)).h y = (traj F s σ).h y := by rw [← hh1, ← hh, e]
        rw [hht] at h3; omega
      · rw [hht]; omega
    · refine Or.inr ⟨fun h => hy (by have := h.2.1; rw [hcy] at this; exact this), Or.inl ?_⟩
      rw [hMt, col_colOp_mul, if_neg (Ne.symm hy)]
  · have hnc : ¬ CallW F s ℓ σ := fun h => by
      obtain ⟨-, -, -, -, j, hj, hp⟩ := h.1
      rw [hcy] at hj hp
      have := hclose j hj; simp [Ctx.p, Ctx.G] at hp; omega
    refine Or.inr ⟨hnc, ?_⟩
    by_cases hy : ℓ = y
    · subst hy
      right
      have hxS : ¬ 2 * (traj F s σ).h x ≤ (traj F s σ).h ℓ := fun h2 => by
        have h3 := hclose x h2; have h4 := hsym ℓ x; linarith
      have hcol : col (traj F s (σ + 1)).Mt ℓ = col Mt ℓ - col Mt x := by
        rw [hMt, col_colOp_mul, if_pos rfl, mulVec_sub, mulVec_ev, mulVec_ev]
      refine ⟨fun e => ?_, ?_⟩
      · rw [hcol, sub_eq_self] at e
        have := congrArg (h₀ ⬝ᵥ ·) e; simp only [hh, dotProduct_zero] at this; have := hpos x; omega
      · rw [← hh1, hcol, dotProduct_sub, hh, hh]; omega
    · left; rw [hMt, col_colOp_mul, if_neg hy]
  · have hnc : ¬ CallW F s ℓ σ := fun h => by
      obtain ⟨-, -, -, -, j, hj, hp⟩ := h.1
      rw [hcy] at hj hp
      have := hclose j hj; simp [Ctx.p, Ctx.G] at hp; omega
    refine Or.inr ⟨hnc, ?_⟩
    have hxS : ¬ 2 * (traj F s σ).h x ≤ (traj F s σ).h y := fun h2 => by
      have h3 := hclose x h2; have h4 := hsym y x; linarith
    set j := (traj F s σ).h x / ((traj F s σ).h y - (traj F s σ).h x) with hj
    have ht0 : 0 < (traj F s σ).h y - (traj F s σ).h x := by omega
    have hjt : j * ((traj F s σ).h y - (traj F s σ).h x) ≤ (traj F s σ).h x := by
      rw [hj]; exact Int.ediv_mul_le _ ht0.ne'
    have hjt2 : (traj F s σ).h x < (j + 1) * ((traj F s σ).h y - (traj F s σ).h x) := by
      rw [hj]; exact Int.lt_ediv_add_one_mul_self _ ht0
    by_cases hx : ℓ = x
    · subst hx
      right
      have hcol : col (traj F s (σ + 1)).Mt ℓ = (1 + j) • col Mt ℓ + (-j) • col Mt y := by
        rw [hMt, col_pdiv_mul Mt hxy, if_pos rfl, neg_smul, sub_eq_add_neg]
      have hj1 : 1 ≤ j := by nlinarith
      have hval : (traj F s (σ + 1)).h ℓ = (1 + j) * (traj F s σ).h ℓ + (-j) * (traj F s σ).h y := by
        rw [← hh1, hcol, dot_lin, hh, hh]
      refine ⟨fun e => ?_, ?_⟩
      · have h3 : (traj F s (σ + 1)).h ℓ = (traj F s σ).h ℓ := by rw [← hh1, ← hh, e]
        rw [hval] at h3
        have h4 : j * ((traj F s σ).h y - (traj F s σ).h ℓ) = 0 := by linarith
        have h5 : 0 < j * ((traj F s σ).h y - (traj F s σ).h ℓ) := mul_pos (by omega) (by omega)
        omega
      · rw [hval]; nlinarith
    · by_cases hy : ℓ = y
      · subst hy
        right
        have hcol : col (traj F s (σ + 1)).Mt ℓ = (-(j + 2)) • col Mt x + (j + 1) • col Mt ℓ := by
          rw [hMt, col_pdiv_mul Mt hxy, if_neg hx, if_pos rfl]
        have hval : (traj F s (σ + 1)).h ℓ = (-(j + 2)) * (traj F s σ).h x + (j + 1) * (traj F s σ).h ℓ := by
          rw [← hh1, hcol, dot_lin, hh, hh]
        refine ⟨fun e => ?_, ?_⟩
        · have h3 : (traj F s (σ + 1)).h ℓ = (traj F s σ).h ℓ := by rw [← hh1, ← hh, e]
          rw [hval] at h3
          have := hpos x
          linarith
        · rw [hval]; nlinarith
      · left; rw [hMt, col_pdiv_mul Mt hxy, if_neg hx, if_neg hy]

end Seg

lemma mulVec_dot (Mt : Mat n) (w z : Vec n) : (Mt *ᵥ w) ⬝ᵥ z = ∑ k, w k * (col Mt k ⬝ᵥ z) := by
  rw [mulVec_eq_sum_col, sum_dotProduct]
  exact sum_congr rfl fun k _ => by rw [smul_dotProduct, smul_eq_mul]

/-- Termwise bound of a nonnegative combination supported on `S`. -/
lemma comb_le {c : Ctx n} {a β w : Vec n} (ha : ∀ k, 0 ≤ a k) (hS : ∀ k, a k ≠ 0 → c.inS k)
    (hw : ∀ k, c.inS k → β k ≤ w k) : ∑ k, a k * β k ≤ ∑ k, w k * a k :=
  sum_le_sum fun k _ => by
    by_cases h : a k = 0
    · simp [h]
    · rw [mul_comm (w k)]; exact mul_le_mul_of_nonneg_left (hw k (hS k h)) (ha k)

section Window

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : Fuel} {s : OSt n}

open Classical in
/-- Cumulative subtraction of the writing calls on `ℓ` before `τ`. -/
noncomputable def cum (F : Fuel) (s : OSt n) (ℓ : Fin n) (τ : ℕ) : Vec n :=
  ∑ σ ∈ (range τ).filter (CallW F s ℓ), (ctxAt F s σ).wend F

/-- The cumulative subtraction at the phase boundary `φ` of the call at `σ`. -/
noncomputable def mom (F : Fuel) (s : OSt n) (ℓ : Fin n) (σ φ : ℕ) : Vec n :=
  cum F s ℓ σ + (ctxAt F s σ).wsq F φ

/-- No `ℓ`-drop in `[τ₁, τ₂)`. -/
def NoDrop (F : Fuel) (s : OSt n) (ℓ : Fin n) (τ₁ τ₂ : ℕ) : Prop := ∀ σ, τ₁ ≤ σ → σ < τ₂ → ¬ LDrop F s ℓ σ

/-- The tracked vector at the phase boundary `φ` of the call at `σ`. -/
def xi (F : Fuel) (s : OSt n) (ℓ : Fin n) (σ φ : ℕ) : Vec n := (traj F s σ).Mt *ᵥ (ev ℓ - (ctxAt F s σ).wsq F φ)

open Classical in
lemma cum_sub (ℓ : Fin n) {τ₁ τ₂ : ℕ} (h : τ₁ ≤ τ₂) :
    cum F s ℓ τ₂ - cum F s ℓ τ₁ = ∑ σ ∈ (Ico τ₁ τ₂).filter (CallW F s ℓ), (ctxAt F s σ).wend F := by
  unfold cum
  rw [sub_eq_iff_eq_add, ← sum_union]
  · congr 1; ext σ; simp only [mem_filter, mem_union, mem_range, mem_Ico]; constructor
    · rintro ⟨h1, h2⟩; by_cases h3 : σ < τ₁
      · exact Or.inr ⟨h3, h2⟩
      · exact Or.inl ⟨⟨by omega, h1⟩, h2⟩
    · rintro (⟨⟨_, h1⟩, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by omega, h2⟩
  · exact disjoint_filter_filter (disjoint_left.2 fun σ h1 h2 => by simp at h1 h2; omega)

variable (hr : RunOK U h₀ P F s)
include hr

open Classical in
/-- **The slot column along a drop-free window** changes only by the writes of the calls on `ℓ`. -/
lemma col_window (ℓ : Fin n) {τ₁ : ℕ} (z : Vec n) : ∀ τ, τ₁ ≤ τ → Alive F s τ → NoDrop F s ℓ τ₁ τ →
    col (traj F s τ₁).Mt ℓ ⬝ᵥ z - col (traj F s τ).Mt ℓ ⬝ᵥ z =
      ∑ σ ∈ (Ico τ₁ τ).filter (CallW F s ℓ), ∑ k, (ctxAt F s σ).wend F k * (col (traj F s σ).Mt k ⬝ᵥ z) := by
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => intro _ _; simp
  | succ τ hτ ih =>
    intro hal hnd
    have ih := ih (alive_mono hal (by omega)) (fun σ h1 h2 => hnd σ h1 (by omega))
    have hN : IsNext F (traj F s τ) := hal τ (by omega)
    rw [sum_filter, sum_Ico_succ_top hτ, ← sum_filter]
    rcases write_l hr (alive_mono hal (by omega)) hN ℓ with ⟨hCW, ε, hε, hcol, hdrop⟩ | ⟨hnc, hcol | hdrop⟩
    · rcases hε with rfl | rfl
      · rw [if_pos hCW, hcol, one_smul, mulVec_sub, mulVec_ev, sub_dotProduct, mulVec_dot]; linarith
      · exact absurd (hdrop rfl) (hnd τ hτ (by omega))
    · rw [if_neg hnc, hcol, add_zero]; exact ih
    · exact absurd hdrop (hnd τ hτ (by omega))

lemma xi_dot (ℓ : Fin n) (σ φ : ℕ) (z : Vec n) :
    xi F s ℓ σ φ ⬝ᵥ z = col (traj F s σ).Mt ℓ ⬝ᵥ z -
      ∑ k, (ctxAt F s σ).wsq F φ k * (col (traj F s σ).Mt k ⬝ᵥ z) := by
  rw [xi, mulVec_sub, mulVec_ev, sub_dotProduct, mulVec_dot]

open Classical in
/-- **The window bound** (`LPB-PROOF.md` Lemma 6.3 + bookkeeping): from a moment `m₁` to a later moment `m₂` of calls
on `ℓ` with no `ℓ`-drop in between, a linear functional `· ⬝ z` of the tracked vector decreases by at most
`Σ_k w_k Δmom_k` whenever `x_k ⬝ z ≤ w_k` for all labels `k` of `S` at the calls on `ℓ` in the window. -/
theorem window_le {ℓ : Fin n} {τ₁ φ₁ τ₂ φ₂ : ℕ} (hC₁ : CallAt F s τ₁) (hy₁ : (ctxAt F s τ₁).y = ℓ)
    (hφ₁ : φ₁ ≤ (ctxAt F s τ₁).nres F) (hC₂ : CallAt F s τ₂) (hy₂ : (ctxAt F s τ₂).y = ℓ)
    (hφ₂ : φ₂ ≤ (ctxAt F s τ₂).nres F)
    (hlex : τ₁ < τ₂ ∨ (τ₁ = τ₂ ∧ φ₁ ≤ φ₂)) (hnd : NoDrop F s ℓ τ₁ τ₂) (z w : Vec n)
    (hw : ∀ σ, τ₁ ≤ σ → σ ≤ τ₂ → CallAt F s σ → (ctxAt F s σ).y = ℓ → ∀ k, (ctxAt F s σ).inS k →
      col (traj F s σ).Mt k ⬝ᵥ z ≤ w k) :
    xi F s ℓ τ₁ φ₁ ⬝ᵥ z - xi F s ℓ τ₂ φ₂ ⬝ᵥ z ≤ ∑ k, w k * (mom F s ℓ τ₂ φ₂ - mom F s ℓ τ₁ φ₁) k := by
  obtain ⟨hnn₁, hsp₁, hmo₁⟩ := ws_facts hr hC₁
  obtain ⟨hnn₂, hsp₂, hmo₂⟩ := ws_facts hr hC₂
  rw [xi_dot hr, xi_dot hr]
  rcases hlex with hlt | ⟨rfl, hle⟩
  · have hN₁ : IsNext F (traj F s τ₁) := hC₂.1 τ₁ hlt
    have hCW₁ : CallW F s ℓ τ₁ := ⟨hC₁, hy₁, hN₁⟩
    obtain ⟨ε, -, -, hWN, hQC⟩ := wend_facts hr hC₁ hN₁
    have hcw := col_window hr ℓ z τ₂ hlt.le hC₂.1 hnd
    have hcs := cum_sub (F := F) (s := s) ℓ hlt.le
    have hsplit : (Ico τ₁ τ₂).filter (CallW F s ℓ) = insert τ₁ ((Ico (τ₁ + 1) τ₂).filter (CallW F s ℓ)) := by
      ext σ; simp only [mem_filter, mem_insert, mem_Ico]; constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; by_cases h : σ = τ₁
        · exact Or.inl h
        · exact Or.inr ⟨⟨by omega, h2⟩, h3⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨⟨le_rfl, hlt⟩, hCW₁⟩
        · exact ⟨⟨by omega, h2⟩, h3⟩
    have hnot : τ₁ ∉ (Ico (τ₁ + 1) τ₂).filter (CallW F s ℓ) := by simp
    rw [hsplit, sum_insert hnot] at hcw hcs
    set rest := (Ico (τ₁ + 1) τ₂).filter (CallW F s ℓ) with hrest
    have hp1 : ∑ k, ((ctxAt F s τ₁).wend F k - (ctxAt F s τ₁).wsq F φ₁ k) * (col (traj F s τ₁).Mt k ⬝ᵥ z) ≤
        ∑ k, w k * ((ctxAt F s τ₁).wend F k - (ctxAt F s τ₁).wsq F φ₁ k) :=
      comb_le (c := ctxAt F s τ₁) (fun k => by have := hmo₁ φ₁ _ hφ₁ le_rfl k; have := hWN k; omega)
        (fun k hk => by
          by_cases h0 : (ctxAt F s τ₁).wsq F φ₁ k = 0
          · rw [h0, sub_zero] at hk; exact hQC.2.1 k hk
          · exact hsp₁ φ₁ hφ₁ k h0)
        (hw τ₁ le_rfl hlt.le hC₁ hy₁)
    have hp2 : ∀ σ ∈ rest,
        ∑ k, (ctxAt F s σ).wend F k * (col (traj F s σ).Mt k ⬝ᵥ z) ≤ ∑ k, w k * (ctxAt F s σ).wend F k := by
      intro σ hσ
      simp only [hrest, mem_filter, mem_Ico] at hσ
      obtain ⟨⟨h1, h2⟩, hCW⟩ := hσ
      obtain ⟨ε', -, -, -, hQ'⟩ := wend_facts hr hCW.1 hCW.2.2
      exact comb_le (c := ctxAt F s σ) hQ'.1 hQ'.2.1 (hw σ (by omega) h2.le hCW.1 hCW.2.1)
    have hp3 : ∑ k, (ctxAt F s τ₂).wsq F φ₂ k * (col (traj F s τ₂).Mt k ⬝ᵥ z) ≤
        ∑ k, w k * (ctxAt F s τ₂).wsq F φ₂ k :=
      comb_le (c := ctxAt F s τ₂) (hnn₂ φ₂ hφ₂) (hsp₂ φ₂ hφ₂) (hw τ₂ hlt.le le_rfl hC₂ hy₂)
    have hmom : ∀ k, (mom F s ℓ τ₂ φ₂ - mom F s ℓ τ₁ φ₁) k =
        ((ctxAt F s τ₁).wend F k - (ctxAt F s τ₁).wsq F φ₁ k) + ∑ σ ∈ rest, (ctxAt F s σ).wend F k +
          (ctxAt F s τ₂).wsq F φ₂ k := by
      intro k
      have := congrFun hcs k
      simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply] at this
      simp only [mom, Pi.sub_apply, Pi.add_apply]
      linarith
    have hR : ∑ k, w k * (mom F s ℓ τ₂ φ₂ - mom F s ℓ τ₁ φ₁) k =
        ∑ k, w k * ((ctxAt F s τ₁).wend F k - (ctxAt F s τ₁).wsq F φ₁ k) +
          ∑ σ ∈ rest, ∑ k, w k * (ctxAt F s σ).wend F k + ∑ k, w k * (ctxAt F s τ₂).wsq F φ₂ k := by
      rw [sum_comm (s := rest), ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [hmom k, ← mul_sum]; ring
    have hL : ∑ k, ((ctxAt F s τ₁).wend F k - (ctxAt F s τ₁).wsq F φ₁ k) * (col (traj F s τ₁).Mt k ⬝ᵥ z) =
        ∑ k, (ctxAt F s τ₁).wend F k * (col (traj F s τ₁).Mt k ⬝ᵥ z) -
          ∑ k, (ctxAt F s τ₁).wsq F φ₁ k * (col (traj F s τ₁).Mt k ⬝ᵥ z) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
    have h2 := sum_le_sum hp2
    rw [hR]
    linarith
  · have hmom : ∀ k, (mom F s ℓ τ₁ φ₂ - mom F s ℓ τ₁ φ₁) k =
        (ctxAt F s τ₁).wsq F φ₂ k - (ctxAt F s τ₁).wsq F φ₁ k := fun k => by
      simp only [mom, Pi.sub_apply, Pi.add_apply]; ring
    have hc := comb_le (c := ctxAt F s τ₁) (a := (ctxAt F s τ₁).wsq F φ₂ - (ctxAt F s τ₁).wsq F φ₁)
      (β := fun k => col (traj F s τ₁).Mt k ⬝ᵥ z) (w := w)
      (fun k => by have := hmo₁ φ₁ φ₂ hle hφ₂ k; simp only [Pi.sub_apply]; omega)
      (fun k hk => by
        simp only [Pi.sub_apply] at hk
        by_cases h0 : (ctxAt F s τ₁).wsq F φ₁ k = 0
        · rw [h0, sub_zero] at hk; exact hsp₁ φ₂ hφ₂ k hk
        · exact hsp₁ φ₁ hφ₁ k h0)
      (hw τ₁ le_rfl le_rfl hC₁ hy₁)
    simp only [Pi.sub_apply] at hc
    have hR : ∑ k, w k * (mom F s ℓ τ₁ φ₂ - mom F s ℓ τ₁ φ₁) k =
        ∑ k, w k * ((ctxAt F s τ₁).wsq F φ₂ k - (ctxAt F s τ₁).wsq F φ₁ k) :=
      sum_congr rfl fun k _ => by rw [hmom k]
    rw [hR]
    have e : ∑ k, ((ctxAt F s τ₁).wsq F φ₂ k - (ctxAt F s τ₁).wsq F φ₁ k) * (col (traj F s τ₁).Mt k ⬝ᵥ z) =
        ∑ k, (ctxAt F s τ₁).wsq F φ₂ k * (col (traj F s τ₁).Mt k ⬝ᵥ z) -
          ∑ k, (ctxAt F s τ₁).wsq F φ₁ k * (col (traj F s τ₁).Mt k ⬝ᵥ z) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
    linarith

/-- The window bound from below (apply `window_le` to `−z`, `−w`). -/
theorem window_ge {ℓ : Fin n} {τ₁ φ₁ τ₂ φ₂ : ℕ} (hC₁ : CallAt F s τ₁) (hy₁ : (ctxAt F s τ₁).y = ℓ)
    (hφ₁ : φ₁ ≤ (ctxAt F s τ₁).nres F) (hC₂ : CallAt F s τ₂) (hy₂ : (ctxAt F s τ₂).y = ℓ)
    (hφ₂ : φ₂ ≤ (ctxAt F s τ₂).nres F)
    (hlex : τ₁ < τ₂ ∨ (τ₁ = τ₂ ∧ φ₁ ≤ φ₂)) (hnd : NoDrop F s ℓ τ₁ τ₂) (z w : Vec n)
    (hw : ∀ σ, τ₁ ≤ σ → σ ≤ τ₂ → CallAt F s σ → (ctxAt F s σ).y = ℓ → ∀ k, (ctxAt F s σ).inS k →
      w k ≤ col (traj F s σ).Mt k ⬝ᵥ z) :
    ∑ k, w k * (mom F s ℓ τ₂ φ₂ - mom F s ℓ τ₁ φ₁) k ≤ xi F s ℓ τ₁ φ₁ ⬝ᵥ z - xi F s ℓ τ₂ φ₂ ⬝ᵥ z := by
  have h := window_le hr hC₁ hy₁ hφ₁ hC₂ hy₂ hφ₂ hlex hnd (-z) (-w) (fun σ h1 h2 hC hy k hk => by
    rw [dotProduct_neg, Pi.neg_apply]; exact neg_le_neg (hw σ h1 h2 hC hy k hk))
  simp only [dotProduct_neg, Pi.neg_apply, neg_mul, sum_neg_distrib] at h
  linarith

open Classical in
/-- Every `ℓ`-drop lowers `bin22 (h_ℓ)`. -/
lemma drops_le (ℓ : Fin n) : ∀ τ, ((range τ).filter (LDrop F s ℓ)).card + bin22 ((traj F s τ).h ℓ) ≤
    bin22 ((traj F s 0).h ℓ)
  | 0 => by simp
  | τ + 1 => by
    have ih := drops_le ℓ τ
    have hpos := (hr.finv (τ + 1)).pos ℓ
    rw [Finset.range_add_one, filter_insert]
    split_ifs with hd
    · have := bin22_lt (by omega) hd.2
      rw [card_insert_of_notMem (by simp)]
      omega
    · have := bin22_mono (hr.hmono τ ℓ)
      omega

end Window

end QuiverMutation.SimpleDesc.Phase
