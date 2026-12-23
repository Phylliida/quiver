import QuiverMutation.SimpleDesc.EvictGroups
import QuiverMutation.SimpleDesc.PhaseLinProp

/-!
# LEVICT (copy of `PhaseLinProp.lean`, moments = selection times): segments and aggregate propagation (`LPB-PROOF.md` §6)

In a group `t` on slot `ℓ`, the segment key `ekap t R` counts the `ℓ`-drops in `[s_t, R.1)`; a segment is a fiber
of `ekap` (no `ℓ`-drop between two of its members). `ECoef ℓ R R' i` is the total subtraction at label `i` from the
start of the phase of `R` to the end of the phase of `R'`.

* `eseg_nodrop`: no `ℓ`-drop between members of a segment;
* `emom_mono`: the cumulative subtraction is monotone in the order of moments;
* `edepth0`: the eanchor of `R` has `ECoef < M` up to any later member (Lemma 6.5), given the eanchor ratio
  `h_ℓ(s_t) ≤ M h_α`.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase UGCharge

variable {n : ℕ}

section Prop1

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n} {B : ℕ} {d : WData n}

open Classical in
/-- Segment key: the number of `ℓ`-drops in `[s_t, R.1)`. -/
noncomputable def ekap (F : EvFuel) (s : OSt n) (B : ℕ) (d : WData n) (t : ℕ) (R : ℕ × ℕ) : ℕ :=
  ((Ico (efirst F s B d t).1 R.1).filter (ELDrop F s (ectxAt F s t).y)).card

open Classical in
/-- The segment of value `c` of the group `t`. -/
noncomputable def ESeg (F : EvFuel) (s : OSt n) (B : ℕ) (d : WData n) (t c : ℕ) : Finset (ℕ × ℕ) :=
  (EGrp F s B d t).filter (fun R => ekap F s B d t R = c)

/-- Total subtraction at `i` between the moments (selection times) of the events `R` and `R'`. -/
noncomputable def ECoef (F : EvFuel) (s : OSt n) (ℓ : Fin n) (R R' : ℕ × ℕ) (i : Fin n) : ℤ :=
  (emom F s ℓ R'.1 (R'.2 / n) - emom F s ℓ R.1 (R.2 / n)) i

open Classical in
lemma eseg_nodrop {t c : ℕ} {R R' : ℕ × ℕ} (hR : R ∈ ESeg F s B d t c) (hR' : R' ∈ ESeg F s B d t c)
    (hle : R.1 ≤ R'.1) : ENoDrop F s (ectxAt F s t).y R.1 R'.1 := by
  simp only [ESeg, mem_filter] at hR hR'
  obtain ⟨hG, hk⟩ := hR
  obtain ⟨-, hk'⟩ := hR'
  have hs : (efirst F s B d t).1 ≤ R.1 := (efirst_spec ⟨R, hG⟩).2 R hG
  intro σ h1 h2 hD
  have hsplit : (Ico (efirst F s B d t).1 R'.1).filter (ELDrop F s (ectxAt F s t).y) =
      (Ico (efirst F s B d t).1 R.1).filter (ELDrop F s (ectxAt F s t).y) ∪
        (Ico R.1 R'.1).filter (ELDrop F s (ectxAt F s t).y) := by
    rw [← filter_union, Ico_union_Ico_eq_Ico hs hle]
  have hdisj : Disjoint ((Ico (efirst F s B d t).1 R.1).filter (ELDrop F s (ectxAt F s t).y))
      ((Ico R.1 R'.1).filter (ELDrop F s (ectxAt F s t).y)) :=
    disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)
  have hc := card_union_of_disjoint hdisj
  rw [← hsplit] at hc
  unfold ekap at hk hk'
  have hpos : 0 < ((Ico R.1 R'.1).filter (ELDrop F s (ectxAt F s t).y)).card :=
    card_pos.2 ⟨σ, mem_filter.2 ⟨mem_Ico.2 ⟨h1, h2⟩, hD⟩⟩
  omega

variable (hr : ERunOK U h₀ P F s)
include hr

/-- The cumulative subtraction is monotone along moments of calls on `ℓ`. -/
lemma emom_mono {ℓ : Fin n} {τ₁ φ₁ τ₂ φ₂ : ℕ} (hC₁ : ECallAt F s τ₁) (hy₁ : (ectxAt F s τ₁).y = ℓ)
    (hφ₁ : φ₁ ≤ (ectxAt F s τ₁).nadm F) (hC₂ : ECallAt F s τ₂) (hφ₂ : φ₂ ≤ (ectxAt F s τ₂).nadm F)
    (hlex : τ₁ < τ₂ ∨ (τ₁ = τ₂ ∧ φ₁ ≤ φ₂)) (k : Fin n) : emom F s ℓ τ₁ φ₁ k ≤ emom F s ℓ τ₂ φ₂ k := by
  classical
  obtain ⟨hnn₁, -, hmo₁⟩ := ews_facts hr hC₁
  obtain ⟨hnn₂, -, -⟩ := ews_facts hr hC₂
  rcases hlex with hlt | ⟨rfl, hle⟩
  · have hN₁ : EIsNext F (etraj F s τ₁) := hC₂.1 τ₁ hlt
    obtain ⟨ε, -, -, hWN, hQC⟩ := ewend_facts hr hC₁ hN₁
    have hcs := congrFun (ecum_sub (F := F) (s := s) ℓ hlt.le) k
    simp only [Pi.sub_apply, Finset.sum_apply] at hcs
    have hmem : τ₁ ∈ (Ico τ₁ τ₂).filter (ECallW F s ℓ) := mem_filter.2 ⟨mem_Ico.2 ⟨le_rfl, hlt⟩, hC₁, hy₁, hN₁⟩
    have hge : (ectxAt F s τ₁).ewend F k ≤ ∑ σ ∈ (Ico τ₁ τ₂).filter (ECallW F s ℓ), (ectxAt F s σ).ewend F k :=
      single_le_sum (f := fun σ => (ectxAt F s σ).ewend F k) (fun σ hσ => by
        simp only [mem_filter] at hσ
        obtain ⟨_, -, -, -, hQ⟩ := ewend_facts hr hσ.2.1 hσ.2.2.2
        exact hQ.1 k) hmem
    have h1 := hmo₁ φ₁ _ hφ₁ le_rfl k
    have h2 := hWN k
    have h3 := hnn₂ φ₂ hφ₂ k
    simp only [emom, Pi.add_apply]
    linarith
  · simp only [emom, Pi.add_apply]
    have := hmo₁ φ₁ φ₂ hle hφ₂ k
    linarith

/-- The moments of two events in key order are in lexicographic order. -/
lemma ekey_mom {R R' : ℕ × ℕ} (hR : R ∈ ERs F s B) (hR' : R' ∈ ERs F s B) (hkey : ekey n F R ≤ ekey n F R') :
    R.1 < R'.1 ∨ (R.1 = R'.1 ∧ R.2 / n ≤ R'.2 / n) := by
  obtain ⟨⟨-, hφ⟩, -⟩ := mem_ERs.1 hR
  obtain ⟨⟨-, hφ'⟩, -⟩ := mem_ERs.1 hR'
  rcases eq_or_lt_of_le hkey with he | hk
  · have := ekey_inj hφ hφ' he; rw [this]; exact Or.inr ⟨rfl, le_rfl⟩
  · rcases ekey_lt hφ' hk with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, Nat.div_le_div_right h2.le⟩

/-- **Lemma 5.3 (depth 0)**: the anchor `α` of a member `R` of a segment has `Coef_α(R, R') < M` for every later
member `R'`, given the anchor ratio `h_ℓ(s_t) ≤ M h_α`. -/
theorem edepth0 (hd : EWOK F s B d) {t c : ℕ} {R R' : ℕ × ℕ} (hR : R ∈ ESeg F s B d t c)
    (hR' : R' ∈ ESeg F s B d t c) (hkey : ekey n F R ≤ ekey n F R') {M : ℝ}
    (hM : ((etraj F s (efirst F s B d t).1).h (ectxAt F s t).y : ℝ) ≤
      M * (etraj F s R.1).h (eanchor F s d R)) :
    (ECoef F s (ectxAt F s t).y R R' (eanchor F s d R) : ℝ) < M := by
  classical
  have hRG : R ∈ EGrp F s B d t := (mem_filter.1 hR).1
  have hRG' : R' ∈ EGrp F s B d t := (mem_filter.1 hR').1
  obtain ⟨hRs, -, hRt, hsv, hsl⟩ := egrp_spec hRG
  obtain ⟨hRs', -, hRt', -, hsl'⟩ := egrp_spec hRG'
  obtain ⟨⟨-, hφ⟩, hC, hlt⟩ := mem_ERs.1 hRs
  obtain ⟨⟨-, hφ'⟩, hC', hlt'⟩ := mem_ERs.1 hRs'
  set ℓ := (ectxAt F s t).y
  set α := eanchor F s d R
  have hα : α ∈ d.K R := eanchor_mem (hd.mem R hRs)
  have hy : (ectxAt F s R.1).y = ℓ := hsl
  have hy' : (ectxAt F s R'.1).y = ℓ := hsl'
  have htr := (hd.rw R hRs).transfer hr (τ := t) hRt hsv
  have hlex := ekey_mom hr hRs hRs' hkey
  have hle1 : R.1 ≤ R'.1 := by rcases hlex with h | h <;> omega
  have hnd := eseg_nodrop hR hR' hle1
  have hgeq := ewindow_ge hr hC hy hlt.1 hC' hy' hlt'.1 hlex hnd h₀
    (fun k => if k = α then (etraj F s R.1).h α else 0) (fun σ h1 h2 hCσ hyσ k hk => by
      rw [dotProduct_comm, eh_colAt hr]
      dsimp only
      split_ifs with hkα
      · subst hkα
        have e2 := ((hd.rw R hRs).transfer hr (τ := σ) h1 (hsv.mono (by omega)) α hα).1
        rw [← eh_colAt hr, ← eh_colAt hr, e2]
      · exact (hr.finv σ).pos k |>.le)
  rw [sum_eq_single α (fun b _ hb => by simp only [if_neg hb, zero_mul])
    (fun h => absurd (mem_univ α) h)] at hgeq
  simp only [if_true] at hgeq
  have hx1 : exi F s ℓ R.1 (R.2 / n) ⬝ᵥ h₀ ≤ (etraj F s R.1).h ℓ := by
    obtain ⟨x, hc, hF, -⟩ := ecallAt_data hr hC
    rw [dotProduct_comm, exi, ← hy, ← ht_eq hr.hU hF]
    obtain ⟨hnn, -, -⟩ := ews_facts hr hC
    have : 0 ≤ (ectxAt F s R.1).h ⬝ᵥ (ectxAt F s R.1).ewsq F (R.2 / n) :=
      sum_nonneg fun l _ => mul_nonneg ((hr.finv R.1).pos l).le (hnn _ hlt.1 l)
    unfold Ctx.ht; simp only [ectxAt] at this ⊢; linarith
  have hx2 : 0 < exi F s ℓ R'.1 (R'.2 / n) ⬝ᵥ h₀ := by
    obtain ⟨x, hc, hF, hcall⟩ := ecallAt_data hr hC'
    rw [dotProduct_comm, exi, ← hy', ← ht_eq hr.hU hF]
    have hbig := ewsq_big hr.hU hF hc hcall hlt'.1
    have hH := (ctxOK_of_frame hr.hU hF hc).Hpos
    omega
  have hst : (etraj F s R.1).h ℓ ≤ (etraj F s (efirst F s B d t).1).h ℓ :=
    hr.hanti ((efirst_spec ⟨R, hRG⟩).2 R hRG) ℓ
  have hαpos : (0 : ℝ) < (etraj F s R.1).h α := by exact_mod_cast (hr.finv R.1).pos α
  have hchain : ((etraj F s R.1).h α : ℝ) * (ECoef F s ℓ R R' α : ℝ) <
      (etraj F s R.1).h α * M := by
    have h1 : (etraj F s R.1).h α * ECoef F s ℓ R R' α < (etraj F s (efirst F s B d t).1).h ℓ := by
      unfold ECoef; linarith
    have h1R : ((etraj F s R.1).h α : ℝ) * (ECoef F s ℓ R R' α : ℝ) <
        ((etraj F s (efirst F s B d t).1).h ℓ : ℝ) := by exact_mod_cast h1
    linarith
  exact lt_of_mul_lt_mul_left hchain hαpos.le

end Prop1

end QuiverMutation.SimpleDesc.Evict
