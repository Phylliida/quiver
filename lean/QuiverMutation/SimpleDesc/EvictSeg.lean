import QuiverMutation.SimpleDesc.EvictLabel
import QuiverMutation.SimpleDesc.PhaseLinSeg

/-!
# LEVICT: slot drops and the bookkeeping (copy of `PhaseLinSeg.lean` for `stepEv`) of a slot along drop-free windows (`LPB-PROOF.md` §6, Lemma 6.3)

* `ELDrop F s ℓ σ`: write `σ` changes the column of slot `ℓ` and lowers its height to `≤ 31/32`;
* `ewrite_l`: a write either is a call on `ℓ` (written column `ε(e_ℓ − W)`, a drop if `ε = −1`), or leaves `x_ℓ`
  unchanged, or is an `ℓ`-drop (close-pair moves on `ℓ`);
* `ecum`/`emom`: cumulative subtraction of the calls on `ℓ`; `ewindow_le`/`ewindow_ge`: along a drop-free window the
  change of a linear functional of the tracked vector is controlled by `Δmom` with weights on `S`.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase UGCharge

variable {n : ℕ}

section Seg

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n}

/-- A call on `ℓ` at `σ` that writes. -/
def ECallW (F : EvFuel) (s : OSt n) (ℓ : Fin n) (σ : ℕ) : Prop :=
  ECallAt F s σ ∧ (ectxAt F s σ).y = ℓ ∧ EIsNext F (etraj F s σ)

/-- An `ℓ`-drop at write `σ`. -/
def ELDrop (F : EvFuel) (s : OSt n) (ℓ : Fin n) (σ : ℕ) : Prop :=
  col (etraj F s (σ + 1)).Mt ℓ ≠ col (etraj F s σ).Mt ℓ ∧ 32 * (etraj F s (σ + 1)).h ℓ ≤ 31 * (etraj F s σ).h ℓ

variable (hr : ERunOK U h₀ P F s)
include hr

/-- Selection states of a call: nonnegative, supported on `S`, nondecreasing. -/
lemma ews_facts {σ : ℕ} (hC : ECallAt F s σ) :
    (∀ φ ≤ (ectxAt F s σ).nadm F, ∀ l, 0 ≤ (ectxAt F s σ).ewsq F φ l) ∧
    (∀ φ ≤ (ectxAt F s σ).nadm F, ∀ l, (ectxAt F s σ).ewsq F φ l ≠ 0 → (ectxAt F s σ).inS l) ∧
    (∀ φ₁ φ₂, φ₁ ≤ φ₂ → φ₂ ≤ (ectxAt F s σ).nadm F → ∀ l,
      (ectxAt F s σ).ewsq F φ₁ l ≤ (ectxAt F s σ).ewsq F φ₂ l) := by
  obtain ⟨x, hc, hF, hcall⟩ := ecallAt_data hr hC
  exact ⟨fun φ hφ l => ewsq_nonneg hr.hU hF hc hcall hφ l, fun φ hφ l hl => ewsq_supp hr.hU hF hc hcall hφ l hl,
    fun φ₁ φ₂ h12 h2 l => ewsq_mono hr.hU hF hc hcall h12 h2 l⟩

/-- The written subtraction of a call that writes: `ok (ewend) ε`, `ewend ≥ W_nadm ≥ 0`, supported on `S`, `QC`. -/
lemma ewend_facts {σ : ℕ} (hC : ECallAt F s σ) (hN : EIsNext F (etraj F s σ)) :
    ∃ ε, evCall (ectxAt F s σ) F = .ok ((ectxAt F s σ).ewend F) ε ∧
      (etraj F s (σ + 1)).Mt = (etraj F s σ).Mt * colOp (ectxAt F s σ).y (ε • (ev (ectxAt F s σ).y - (ectxAt F s σ).ewend F)) ∧
      (∀ l, (ectxAt F s σ).ewsq F ((ectxAt F s σ).nadm F) l ≤ (ectxAt F s σ).ewend F l) ∧
      QC (ectxAt F s σ) ((ectxAt F s σ).ewend F) ε := by
  obtain ⟨M, hM⟩ := hN
  obtain ⟨W, ε, hW, rfl⟩ := ecallAt_next hC hM
  have hwe : (ectxAt F s σ).ewend F = W := ewend_eq _ F hW
  obtain ⟨x, hc, hF, hcall⟩ := ecallAt_data hr hC
  obtain ⟨hQC, Wp, hNp, -, -, -, hpW, -⟩ := end_spec hr.hU hr.hV hF hc hcall hW
  rw [hwe]
  refine ⟨ε, hW, ?_, fun l => le_trans (hNp l) (hpW l), hQC⟩
  show (eostep F (etraj F s σ)).Mt = _; unfold eostep; rw [hM]

/-- **The kinds of a write for slot `ℓ`**: a call on `ℓ` (writing `ε (e_ℓ − wend)`, an `ℓ`-drop if `ε = −1`),
or `x_ℓ` unchanged, or an `ℓ`-drop. -/
lemma ewrite_l {σ : ℕ} (hal : EAlive F s σ) (hN : EIsNext F (etraj F s σ)) (ℓ : Fin n) :
    (ECallW F s ℓ σ ∧ ∃ ε, (ε = 1 ∨ ε = -1) ∧
      col (etraj F s (σ + 1)).Mt ℓ = ε • ((etraj F s σ).Mt *ᵥ (ev ℓ - (ectxAt F s σ).ewend F)) ∧
      (ε = -1 → ELDrop F s ℓ σ)) ∨
    (¬ ECallW F s ℓ σ ∧ (col (etraj F s (σ + 1)).Mt ℓ = col (etraj F s σ).Mt ℓ ∨ ELDrop F s ℓ σ)) := by
  obtain ⟨M, hM⟩ := hN
  have hMt : (etraj F s (σ + 1)).Mt = (etraj F s σ).Mt * M := by
    show (eostep F (etraj F s σ)).Mt = _; unfold eostep; rw [hM]
  obtain ⟨x, y, hc, hne, hcase⟩ := estep_cases hM
  have hcy : ectxAt F s σ = ⟨(etraj F s σ).E, (etraj F s σ).h, y⟩ := by simp only [ectxAt, hc]; rfl
  have hxy := choosePair_ne hc
  have hlt : (etraj F s σ).h x < (etraj F s σ).h y := by
    rcases (choosePair_spec hc).2.1 with h1 | h1
    · exact h1
    · exact absurd h1.1 hne
  have hxyp := (choosePair_spec hc).1
  have hpos := (hr.finv σ).pos
  have hh := eh_colAt hr σ
  have hh1 := eh_colAt hr (σ + 1)
  have hsym : ∀ a c, symA (etraj F s σ).E a c = symA (etraj F s σ).E c a := fun a c => by simp [symA, add_comm]
  set Mt := (etraj F s σ).Mt with hMtdef
  rcases hcase with ⟨hcall, W, ε, hW, rfl⟩ | ⟨hclose, h1, rfl⟩ | ⟨hclose, h2, rfl⟩
  · have hC : ECallAt F s σ := ⟨hal, x, by rw [hcy]; exact hc, by rw [hcy]; exact hne, by rw [hcy]; exact hcall⟩
    by_cases hy : y = ℓ
    · subst hy
      have hCW : ECallW F s y σ := ⟨hC, by rw [hcy], ⟨_, hM⟩⟩
      obtain ⟨ε', hW', hMt', -, hQC⟩ := ewend_facts hr hC ⟨_, hM⟩
      rw [hcy] at hW'
      rw [hW] at hW'
      simp only [Ctx.CO.ok.injEq] at hW'
      obtain ⟨hWe, rfl⟩ := hW'
      have hwe : (ectxAt F s σ).ewend F = W := by rw [hcy]; exact hWe.symm
      have hcol : col (etraj F s (σ + 1)).Mt y = ε • (Mt *ᵥ (ev y - (ectxAt F s σ).ewend F)) := by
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
      have hht : (etraj F s (σ + 1)).h y = -(⟨(etraj F s σ).E, (etraj F s σ).h, y⟩ : Ctx n).ht W := by
        rw [← hh1, hcol, hwe, neg_one_smul, dotProduct_neg, dotProduct_mulVec, ← (hr.finv σ).hh]
        simp [Ctx.ht, dotProduct_sub, ev]
      have hH : 0 < (⟨(etraj F s σ).E, (etraj F s σ).h, y⟩ : Ctx n).H := hpos y
      simp only [Ctx.H] at hhalf hH
      refine ⟨fun e => ?_, ?_⟩
      · have h3 : (etraj F s (σ + 1)).h y = (etraj F s σ).h y := by rw [← hh1, ← hh, e]
        rw [hht] at h3; omega
      · rw [hht]; omega
    · refine Or.inr ⟨fun h => hy (by have := h.2.1; rw [hcy] at this; exact this), Or.inl ?_⟩
      rw [hMt, col_colOp_mul, if_neg (Ne.symm hy)]
  · have hnc : ¬ ECallW F s ℓ σ := fun h => by
      obtain ⟨-, -, -, -, j, hj, hp⟩ := h.1
      rw [hcy] at hj hp
      have := hclose j hj; simp [Ctx.p, Ctx.G] at hp; omega
    refine Or.inr ⟨hnc, ?_⟩
    by_cases hy : ℓ = y
    · subst hy
      right
      have hxS : ¬ 2 * (etraj F s σ).h x ≤ (etraj F s σ).h ℓ := fun h2 => by
        have h3 := hclose x h2; have h4 := hsym ℓ x; linarith
      have hcol : col (etraj F s (σ + 1)).Mt ℓ = col Mt ℓ - col Mt x := by
        rw [hMt, col_colOp_mul, if_pos rfl, mulVec_sub, mulVec_ev, mulVec_ev]
      refine ⟨fun e => ?_, ?_⟩
      · rw [hcol, sub_eq_self] at e
        have := congrArg (h₀ ⬝ᵥ ·) e; simp only [hh, dotProduct_zero] at this; have := hpos x; omega
      · rw [← hh1, hcol, dotProduct_sub, hh, hh]; omega
    · left; rw [hMt, col_colOp_mul, if_neg hy]
  · have hnc : ¬ ECallW F s ℓ σ := fun h => by
      obtain ⟨-, -, -, -, j, hj, hp⟩ := h.1
      rw [hcy] at hj hp
      have := hclose j hj; simp [Ctx.p, Ctx.G] at hp; omega
    refine Or.inr ⟨hnc, ?_⟩
    have hxS : ¬ 2 * (etraj F s σ).h x ≤ (etraj F s σ).h y := fun h2 => by
      have h3 := hclose x h2; have h4 := hsym y x; linarith
    set j := (etraj F s σ).h x / ((etraj F s σ).h y - (etraj F s σ).h x) with hj
    have ht0 : 0 < (etraj F s σ).h y - (etraj F s σ).h x := by omega
    have hjt : j * ((etraj F s σ).h y - (etraj F s σ).h x) ≤ (etraj F s σ).h x := by
      rw [hj]; exact Int.ediv_mul_le _ ht0.ne'
    have hjt2 : (etraj F s σ).h x < (j + 1) * ((etraj F s σ).h y - (etraj F s σ).h x) := by
      rw [hj]; exact Int.lt_ediv_add_one_mul_self _ ht0
    by_cases hx : ℓ = x
    · subst hx
      right
      have hcol : col (etraj F s (σ + 1)).Mt ℓ = (1 + j) • col Mt ℓ + (-j) • col Mt y := by
        rw [hMt, col_pdiv_mul Mt hxy, if_pos rfl, neg_smul, sub_eq_add_neg]
      have hj1 : 1 ≤ j := by nlinarith
      have hval : (etraj F s (σ + 1)).h ℓ = (1 + j) * (etraj F s σ).h ℓ + (-j) * (etraj F s σ).h y := by
        rw [← hh1, hcol, dot_lin, hh, hh]
      refine ⟨fun e => ?_, ?_⟩
      · have h3 : (etraj F s (σ + 1)).h ℓ = (etraj F s σ).h ℓ := by rw [← hh1, ← hh, e]
        rw [hval] at h3
        have h4 : j * ((etraj F s σ).h y - (etraj F s σ).h ℓ) = 0 := by linarith
        have h5 : 0 < j * ((etraj F s σ).h y - (etraj F s σ).h ℓ) := mul_pos (by omega) (by omega)
        omega
      · rw [hval]; nlinarith
    · by_cases hy : ℓ = y
      · subst hy
        right
        have hcol : col (etraj F s (σ + 1)).Mt ℓ = (-(j + 2)) • col Mt x + (j + 1) • col Mt ℓ := by
          rw [hMt, col_pdiv_mul Mt hxy, if_neg hx, if_pos rfl]
        have hval : (etraj F s (σ + 1)).h ℓ = (-(j + 2)) * (etraj F s σ).h x + (j + 1) * (etraj F s σ).h ℓ := by
          rw [← hh1, hcol, dot_lin, hh, hh]
        refine ⟨fun e => ?_, ?_⟩
        · have h3 : (etraj F s (σ + 1)).h ℓ = (etraj F s σ).h ℓ := by rw [← hh1, ← hh, e]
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

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n}

open Classical in
/-- Cumulative subtraction of the writing calls on `ℓ` before `τ`. -/
noncomputable def ecum (F : EvFuel) (s : OSt n) (ℓ : Fin n) (τ : ℕ) : Vec n :=
  ∑ σ ∈ (range τ).filter (ECallW F s ℓ), (ectxAt F s σ).ewend F

/-- The cumulative subtraction at the phase boundary `φ` of the call at `σ`. -/
noncomputable def emom (F : EvFuel) (s : OSt n) (ℓ : Fin n) (σ φ : ℕ) : Vec n :=
  ecum F s ℓ σ + (ectxAt F s σ).ewsq F φ

/-- No `ℓ`-drop in `[τ₁, τ₂)`. -/
def ENoDrop (F : EvFuel) (s : OSt n) (ℓ : Fin n) (τ₁ τ₂ : ℕ) : Prop := ∀ σ, τ₁ ≤ σ → σ < τ₂ → ¬ ELDrop F s ℓ σ

/-- The tracked vector at the phase boundary `φ` of the call at `σ`. -/
def exi (F : EvFuel) (s : OSt n) (ℓ : Fin n) (σ φ : ℕ) : Vec n := (etraj F s σ).Mt *ᵥ (ev ℓ - (ectxAt F s σ).ewsq F φ)

open Classical in
lemma ecum_sub (ℓ : Fin n) {τ₁ τ₂ : ℕ} (h : τ₁ ≤ τ₂) :
    ecum F s ℓ τ₂ - ecum F s ℓ τ₁ = ∑ σ ∈ (Ico τ₁ τ₂).filter (ECallW F s ℓ), (ectxAt F s σ).ewend F := by
  unfold ecum
  rw [sub_eq_iff_eq_add, ← sum_union]
  · congr 1; ext σ; simp only [mem_filter, mem_union, mem_range, mem_Ico]; constructor
    · rintro ⟨h1, h2⟩; by_cases h3 : σ < τ₁
      · exact Or.inr ⟨h3, h2⟩
      · exact Or.inl ⟨⟨by omega, h1⟩, h2⟩
    · rintro (⟨⟨_, h1⟩, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by omega, h2⟩
  · exact disjoint_filter_filter (disjoint_left.2 fun σ h1 h2 => by simp at h1 h2; omega)

variable (hr : ERunOK U h₀ P F s)
include hr

open Classical in
/-- **The slot column along a drop-free window** changes only by the writes of the calls on `ℓ`. -/
lemma ecol_window (ℓ : Fin n) {τ₁ : ℕ} (z : Vec n) : ∀ τ, τ₁ ≤ τ → EAlive F s τ → ENoDrop F s ℓ τ₁ τ →
    col (etraj F s τ₁).Mt ℓ ⬝ᵥ z - col (etraj F s τ).Mt ℓ ⬝ᵥ z =
      ∑ σ ∈ (Ico τ₁ τ).filter (ECallW F s ℓ), ∑ k, (ectxAt F s σ).ewend F k * (col (etraj F s σ).Mt k ⬝ᵥ z) := by
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base => intro _ _; simp
  | succ τ hτ ih =>
    intro hal hnd
    have ih := ih (ealive_mono hal (by omega)) (fun σ h1 h2 => hnd σ h1 (by omega))
    have hN : EIsNext F (etraj F s τ) := hal τ (by omega)
    rw [sum_filter, sum_Ico_succ_top hτ, ← sum_filter]
    rcases ewrite_l hr (ealive_mono hal (by omega)) hN ℓ with ⟨hCW, ε, hε, hcol, hdrop⟩ | ⟨hnc, hcol | hdrop⟩
    · rcases hε with rfl | rfl
      · rw [if_pos hCW, hcol, one_smul, mulVec_sub, mulVec_ev, sub_dotProduct, mulVec_dot]; linarith
      · exact absurd (hdrop rfl) (hnd τ hτ (by omega))
    · rw [if_neg hnc, hcol, add_zero]; exact ih
    · exact absurd hdrop (hnd τ hτ (by omega))

lemma exi_dot (ℓ : Fin n) (σ φ : ℕ) (z : Vec n) :
    exi F s ℓ σ φ ⬝ᵥ z = col (etraj F s σ).Mt ℓ ⬝ᵥ z -
      ∑ k, (ectxAt F s σ).ewsq F φ k * (col (etraj F s σ).Mt k ⬝ᵥ z) := by
  rw [exi, mulVec_sub, mulVec_ev, sub_dotProduct, mulVec_dot]

open Classical in
/-- **The window bound** (`LPB-PROOF.md` Lemma 6.3 + bookkeeping): from a moment `m₁` to a later moment `m₂` of calls
on `ℓ` with no `ℓ`-drop in between, a linear functional `· ⬝ z` of the tracked vector decreases by at most
`Σ_k w_k Δmom_k` whenever `x_k ⬝ z ≤ w_k` for all labels `k` of `S` at the calls on `ℓ` in the window. -/
theorem ewindow_le {ℓ : Fin n} {τ₁ φ₁ τ₂ φ₂ : ℕ} (hC₁ : ECallAt F s τ₁) (hy₁ : (ectxAt F s τ₁).y = ℓ)
    (hφ₁ : φ₁ ≤ (ectxAt F s τ₁).nadm F) (hC₂ : ECallAt F s τ₂) (hy₂ : (ectxAt F s τ₂).y = ℓ)
    (hφ₂ : φ₂ ≤ (ectxAt F s τ₂).nadm F)
    (hlex : τ₁ < τ₂ ∨ (τ₁ = τ₂ ∧ φ₁ ≤ φ₂)) (hnd : ENoDrop F s ℓ τ₁ τ₂) (z w : Vec n)
    (hw : ∀ σ, τ₁ ≤ σ → σ ≤ τ₂ → ECallAt F s σ → (ectxAt F s σ).y = ℓ → ∀ k, (ectxAt F s σ).inS k →
      col (etraj F s σ).Mt k ⬝ᵥ z ≤ w k) :
    exi F s ℓ τ₁ φ₁ ⬝ᵥ z - exi F s ℓ τ₂ φ₂ ⬝ᵥ z ≤ ∑ k, w k * (emom F s ℓ τ₂ φ₂ - emom F s ℓ τ₁ φ₁) k := by
  obtain ⟨hnn₁, hsp₁, hmo₁⟩ := ews_facts hr hC₁
  obtain ⟨hnn₂, hsp₂, hmo₂⟩ := ews_facts hr hC₂
  rw [exi_dot hr, exi_dot hr]
  rcases hlex with hlt | ⟨rfl, hle⟩
  · have hN₁ : EIsNext F (etraj F s τ₁) := hC₂.1 τ₁ hlt
    have hCW₁ : ECallW F s ℓ τ₁ := ⟨hC₁, hy₁, hN₁⟩
    obtain ⟨ε, -, -, hWN, hQC⟩ := ewend_facts hr hC₁ hN₁
    have hcw := ecol_window hr ℓ z τ₂ hlt.le hC₂.1 hnd
    have hcs := ecum_sub (F := F) (s := s) ℓ hlt.le
    have hsplit : (Ico τ₁ τ₂).filter (ECallW F s ℓ) = insert τ₁ ((Ico (τ₁ + 1) τ₂).filter (ECallW F s ℓ)) := by
      ext σ; simp only [mem_filter, mem_insert, mem_Ico]; constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; by_cases h : σ = τ₁
        · exact Or.inl h
        · exact Or.inr ⟨⟨by omega, h2⟩, h3⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨⟨le_rfl, hlt⟩, hCW₁⟩
        · exact ⟨⟨by omega, h2⟩, h3⟩
    have hnot : τ₁ ∉ (Ico (τ₁ + 1) τ₂).filter (ECallW F s ℓ) := by simp
    rw [hsplit, sum_insert hnot] at hcw hcs
    set rest := (Ico (τ₁ + 1) τ₂).filter (ECallW F s ℓ) with hrest
    have hp1 : ∑ k, ((ectxAt F s τ₁).ewend F k - (ectxAt F s τ₁).ewsq F φ₁ k) * (col (etraj F s τ₁).Mt k ⬝ᵥ z) ≤
        ∑ k, w k * ((ectxAt F s τ₁).ewend F k - (ectxAt F s τ₁).ewsq F φ₁ k) :=
      comb_le (c := ectxAt F s τ₁) (fun k => by have := hmo₁ φ₁ _ hφ₁ le_rfl k; have := hWN k; omega)
        (fun k hk => by
          by_cases h0 : (ectxAt F s τ₁).ewsq F φ₁ k = 0
          · rw [h0, sub_zero] at hk; exact hQC.2.1 k hk
          · exact hsp₁ φ₁ hφ₁ k h0)
        (hw τ₁ le_rfl hlt.le hC₁ hy₁)
    have hp2 : ∀ σ ∈ rest,
        ∑ k, (ectxAt F s σ).ewend F k * (col (etraj F s σ).Mt k ⬝ᵥ z) ≤ ∑ k, w k * (ectxAt F s σ).ewend F k := by
      intro σ hσ
      simp only [hrest, mem_filter, mem_Ico] at hσ
      obtain ⟨⟨h1, h2⟩, hCW⟩ := hσ
      obtain ⟨ε', -, -, -, hQ'⟩ := ewend_facts hr hCW.1 hCW.2.2
      exact comb_le (c := ectxAt F s σ) hQ'.1 hQ'.2.1 (hw σ (by omega) h2.le hCW.1 hCW.2.1)
    have hp3 : ∑ k, (ectxAt F s τ₂).ewsq F φ₂ k * (col (etraj F s τ₂).Mt k ⬝ᵥ z) ≤
        ∑ k, w k * (ectxAt F s τ₂).ewsq F φ₂ k :=
      comb_le (c := ectxAt F s τ₂) (hnn₂ φ₂ hφ₂) (hsp₂ φ₂ hφ₂) (hw τ₂ hlt.le le_rfl hC₂ hy₂)
    have hmom : ∀ k, (emom F s ℓ τ₂ φ₂ - emom F s ℓ τ₁ φ₁) k =
        ((ectxAt F s τ₁).ewend F k - (ectxAt F s τ₁).ewsq F φ₁ k) + ∑ σ ∈ rest, (ectxAt F s σ).ewend F k +
          (ectxAt F s τ₂).ewsq F φ₂ k := by
      intro k
      have := congrFun hcs k
      simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply] at this
      simp only [emom, Pi.sub_apply, Pi.add_apply]
      linarith
    have hR : ∑ k, w k * (emom F s ℓ τ₂ φ₂ - emom F s ℓ τ₁ φ₁) k =
        ∑ k, w k * ((ectxAt F s τ₁).ewend F k - (ectxAt F s τ₁).ewsq F φ₁ k) +
          ∑ σ ∈ rest, ∑ k, w k * (ectxAt F s σ).ewend F k + ∑ k, w k * (ectxAt F s τ₂).ewsq F φ₂ k := by
      rw [sum_comm (s := rest), ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [hmom k, ← mul_sum]; ring
    have hL : ∑ k, ((ectxAt F s τ₁).ewend F k - (ectxAt F s τ₁).ewsq F φ₁ k) * (col (etraj F s τ₁).Mt k ⬝ᵥ z) =
        ∑ k, (ectxAt F s τ₁).ewend F k * (col (etraj F s τ₁).Mt k ⬝ᵥ z) -
          ∑ k, (ectxAt F s τ₁).ewsq F φ₁ k * (col (etraj F s τ₁).Mt k ⬝ᵥ z) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
    have h2 := sum_le_sum hp2
    rw [hR]
    linarith
  · have hmom : ∀ k, (emom F s ℓ τ₁ φ₂ - emom F s ℓ τ₁ φ₁) k =
        (ectxAt F s τ₁).ewsq F φ₂ k - (ectxAt F s τ₁).ewsq F φ₁ k := fun k => by
      simp only [emom, Pi.sub_apply, Pi.add_apply]; ring
    have hc := comb_le (c := ectxAt F s τ₁) (a := (ectxAt F s τ₁).ewsq F φ₂ - (ectxAt F s τ₁).ewsq F φ₁)
      (β := fun k => col (etraj F s τ₁).Mt k ⬝ᵥ z) (w := w)
      (fun k => by have := hmo₁ φ₁ φ₂ hle hφ₂ k; simp only [Pi.sub_apply]; omega)
      (fun k hk => by
        simp only [Pi.sub_apply] at hk
        by_cases h0 : (ectxAt F s τ₁).ewsq F φ₁ k = 0
        · rw [h0, sub_zero] at hk; exact hsp₁ φ₂ hφ₂ k hk
        · exact hsp₁ φ₁ hφ₁ k h0)
      (hw τ₁ le_rfl le_rfl hC₁ hy₁)
    simp only [Pi.sub_apply] at hc
    have hR : ∑ k, w k * (emom F s ℓ τ₁ φ₂ - emom F s ℓ τ₁ φ₁) k =
        ∑ k, w k * ((ectxAt F s τ₁).ewsq F φ₂ k - (ectxAt F s τ₁).ewsq F φ₁ k) :=
      sum_congr rfl fun k _ => by rw [hmom k]
    rw [hR]
    have e : ∑ k, ((ectxAt F s τ₁).ewsq F φ₂ k - (ectxAt F s τ₁).ewsq F φ₁ k) * (col (etraj F s τ₁).Mt k ⬝ᵥ z) =
        ∑ k, (ectxAt F s τ₁).ewsq F φ₂ k * (col (etraj F s τ₁).Mt k ⬝ᵥ z) -
          ∑ k, (ectxAt F s τ₁).ewsq F φ₁ k * (col (etraj F s τ₁).Mt k ⬝ᵥ z) := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
    linarith

/-- The window bound from below (apply `ewindow_le` to `−z`, `−w`). -/
theorem ewindow_ge {ℓ : Fin n} {τ₁ φ₁ τ₂ φ₂ : ℕ} (hC₁ : ECallAt F s τ₁) (hy₁ : (ectxAt F s τ₁).y = ℓ)
    (hφ₁ : φ₁ ≤ (ectxAt F s τ₁).nadm F) (hC₂ : ECallAt F s τ₂) (hy₂ : (ectxAt F s τ₂).y = ℓ)
    (hφ₂ : φ₂ ≤ (ectxAt F s τ₂).nadm F)
    (hlex : τ₁ < τ₂ ∨ (τ₁ = τ₂ ∧ φ₁ ≤ φ₂)) (hnd : ENoDrop F s ℓ τ₁ τ₂) (z w : Vec n)
    (hw : ∀ σ, τ₁ ≤ σ → σ ≤ τ₂ → ECallAt F s σ → (ectxAt F s σ).y = ℓ → ∀ k, (ectxAt F s σ).inS k →
      w k ≤ col (etraj F s σ).Mt k ⬝ᵥ z) :
    ∑ k, w k * (emom F s ℓ τ₂ φ₂ - emom F s ℓ τ₁ φ₁) k ≤ exi F s ℓ τ₁ φ₁ ⬝ᵥ z - exi F s ℓ τ₂ φ₂ ⬝ᵥ z := by
  have h := ewindow_le hr hC₁ hy₁ hφ₁ hC₂ hy₂ hφ₂ hlex hnd (-z) (-w) (fun σ h1 h2 hC hy k hk => by
    rw [dotProduct_neg, Pi.neg_apply]; exact neg_le_neg (hw σ h1 h2 hC hy k hk))
  simp only [dotProduct_neg, Pi.neg_apply, neg_mul, sum_neg_distrib] at h
  linarith

open Classical in
/-- Every `ℓ`-drop lowers `bin22 (h_ℓ)`. -/
lemma edrops_le (ℓ : Fin n) : ∀ τ, ((range τ).filter (ELDrop F s ℓ)).card + bin22 ((etraj F s τ).h ℓ) ≤
    bin22 ((etraj F s 0).h ℓ)
  | 0 => by simp
  | τ + 1 => by
    have ih := edrops_le ℓ τ
    have hpos := (hr.finv (τ + 1)).pos ℓ
    rw [Finset.range_add_one, filter_insert]
    split_ifs with hd
    · have := bin22_lt (by omega) hd.2
      rw [card_insert_of_notMem (by simp)]
      omega
    · have := bin22_mono (hr.hmono τ ℓ)
      omega

end Window

end QuiverMutation.SimpleDesc.Evict
