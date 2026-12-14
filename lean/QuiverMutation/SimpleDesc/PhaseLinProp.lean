import QuiverMutation.SimpleDesc.PhaseLinGroups

/-!
# LPB: segments and aggregate propagation (`LPB-PROOF.md` §6)

In a group `t` on slot `ℓ`, the segment key `kap t R` counts the `ℓ`-drops in `[s_t, R.1)`; a segment is a fiber
of `kap` (no `ℓ`-drop between two of its members). `Coef ℓ R R' i` is the total subtraction at label `i` from the
start of the phase of `R` to the end of the phase of `R'`.

* `seg_nodrop`: no `ℓ`-drop between members of a segment;
* `mom_mono`: the cumulative subtraction is monotone in the order of moments;
* `depth0`: the anchor of `R` has `Coef < M` up to any later member (Lemma 6.5), given the anchor ratio
  `h_ℓ(s_t) ≤ M h_α`.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset UGCharge

variable {n : ℕ}

section Prop1

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : Fuel} {s : OSt n} {B : ℕ} {d : WData n}

open Classical in
/-- Segment key: the number of `ℓ`-drops in `[s_t, R.1)`. -/
noncomputable def kap (F : Fuel) (s : OSt n) (B : ℕ) (d : WData n) (t : ℕ) (R : ℕ × ℕ) : ℕ :=
  ((Ico (first F s B d t).1 R.1).filter (LDrop F s (ctxAt F s t).y)).card

open Classical in
/-- The segment of value `c` of the group `t`. -/
noncomputable def Seg (F : Fuel) (s : OSt n) (B : ℕ) (d : WData n) (t c : ℕ) : Finset (ℕ × ℕ) :=
  (Grp F s B d t).filter (fun R => kap F s B d t R = c)

/-- Total subtraction at `i` from the start of the phase of `R` to the end of the phase of `R'`. -/
noncomputable def Coef (F : Fuel) (s : OSt n) (ℓ : Fin n) (R R' : ℕ × ℕ) (i : Fin n) : ℤ :=
  (mom F s ℓ R'.1 (R'.2 + 1) - mom F s ℓ R.1 R.2) i

open Classical in
lemma seg_nodrop {t c : ℕ} {R R' : ℕ × ℕ} (hR : R ∈ Seg F s B d t c) (hR' : R' ∈ Seg F s B d t c)
    (hle : R.1 ≤ R'.1) : NoDrop F s (ctxAt F s t).y R.1 R'.1 := by
  simp only [Seg, mem_filter] at hR hR'
  obtain ⟨hG, hk⟩ := hR
  obtain ⟨-, hk'⟩ := hR'
  have hs : (first F s B d t).1 ≤ R.1 := (first_spec ⟨R, hG⟩).2 R hG
  intro σ h1 h2 hD
  have hsplit : (Ico (first F s B d t).1 R'.1).filter (LDrop F s (ctxAt F s t).y) =
      (Ico (first F s B d t).1 R.1).filter (LDrop F s (ctxAt F s t).y) ∪
        (Ico R.1 R'.1).filter (LDrop F s (ctxAt F s t).y) := by
    rw [← filter_union, Ico_union_Ico_eq_Ico hs hle]
  have hdisj : Disjoint ((Ico (first F s B d t).1 R.1).filter (LDrop F s (ctxAt F s t).y))
      ((Ico R.1 R'.1).filter (LDrop F s (ctxAt F s t).y)) :=
    disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)
  have hc := card_union_of_disjoint hdisj
  rw [← hsplit] at hc
  unfold kap at hk hk'
  have hpos : 0 < ((Ico R.1 R'.1).filter (LDrop F s (ctxAt F s t).y)).card :=
    card_pos.2 ⟨σ, mem_filter.2 ⟨mem_Ico.2 ⟨h1, h2⟩, hD⟩⟩
  omega

variable (hr : RunOK U h₀ P F s)
include hr

/-- The cumulative subtraction is monotone along moments of calls on `ℓ`. -/
lemma mom_mono {ℓ : Fin n} {τ₁ φ₁ τ₂ φ₂ : ℕ} (hC₁ : CallAt F s τ₁) (hy₁ : (ctxAt F s τ₁).y = ℓ)
    (hφ₁ : φ₁ ≤ (ctxAt F s τ₁).nres F) (hC₂ : CallAt F s τ₂) (hφ₂ : φ₂ ≤ (ctxAt F s τ₂).nres F)
    (hlex : τ₁ < τ₂ ∨ (τ₁ = τ₂ ∧ φ₁ ≤ φ₂)) (k : Fin n) : mom F s ℓ τ₁ φ₁ k ≤ mom F s ℓ τ₂ φ₂ k := by
  classical
  obtain ⟨hnn₁, -, hmo₁⟩ := ws_facts hr hC₁
  obtain ⟨hnn₂, -, -⟩ := ws_facts hr hC₂
  rcases hlex with hlt | ⟨rfl, hle⟩
  · have hN₁ : IsNext F (traj F s τ₁) := hC₂.1 τ₁ hlt
    obtain ⟨ε, -, -, hWN, hQC⟩ := wend_facts hr hC₁ hN₁
    have hcs := congrFun (cum_sub (F := F) (s := s) ℓ hlt.le) k
    simp only [Pi.sub_apply, Finset.sum_apply] at hcs
    have hmem : τ₁ ∈ (Ico τ₁ τ₂).filter (CallW F s ℓ) := mem_filter.2 ⟨mem_Ico.2 ⟨le_rfl, hlt⟩, hC₁, hy₁, hN₁⟩
    have hge : (ctxAt F s τ₁).wend F k ≤ ∑ σ ∈ (Ico τ₁ τ₂).filter (CallW F s ℓ), (ctxAt F s σ).wend F k :=
      single_le_sum (f := fun σ => (ctxAt F s σ).wend F k) (fun σ hσ => by
        simp only [mem_filter] at hσ
        obtain ⟨_, -, -, -, hQ⟩ := wend_facts hr hσ.2.1 hσ.2.2.2
        exact hQ.1 k) hmem
    have h1 := hmo₁ φ₁ _ hφ₁ le_rfl k
    have h2 := hWN k
    have h3 := hnn₂ φ₂ hφ₂ k
    simp only [mom, Pi.add_apply]
    linarith
  · simp only [mom, Pi.add_apply]
    have := hmo₁ φ₁ φ₂ hle hφ₂ k
    linarith

/-- **Lemma 6.5 (depth 0)**: the anchor `α` of a member `R` of a segment has `Coef_α(R, R') < M` for every later
member `R'`, given the anchor ratio `h_ℓ(s_t) ≤ M h_α`. -/
theorem depth0 (hd : WOK F s B d) {t c : ℕ} {R R' : ℕ × ℕ} (hR : R ∈ Seg F s B d t c)
    (hR' : R' ∈ Seg F s B d t c) (hkey : key F R ≤ key F R') {M : ℝ}
    (hM : ((traj F s (first F s B d t).1).h (ctxAt F s t).y : ℝ) ≤
      M * (traj F s R.1).h (anchor F s d R)) :
    (Coef F s (ctxAt F s t).y R R' (anchor F s d R) : ℝ) < M := by
  classical
  have hRG : R ∈ Grp F s B d t := (mem_filter.1 hR).1
  have hRG' : R' ∈ Grp F s B d t := (mem_filter.1 hR').1
  obtain ⟨hRs, -, hRt, hsv, hsl⟩ := grp_spec hRG
  obtain ⟨hRs', -, hRt', -, hsl'⟩ := grp_spec hRG'
  obtain ⟨⟨-, hφ⟩, hC, hlt⟩ := mem_Rs.1 hRs
  obtain ⟨⟨-, hφ'⟩, hC', hlt'⟩ := mem_Rs.1 hRs'
  set ℓ := (ctxAt F s t).y
  set α := anchor F s d R
  have hα : α ∈ d.K R := anchor_mem (hd.mem R hRs)
  have hy : (ctxAt F s R.1).y = ℓ := hsl
  have hy' : (ctxAt F s R'.1).y = ℓ := hsl'
  have htr := (hd.rw R hRs).transfer hr (τ := t) hRt hsv
  have hlex : R.1 < R'.1 ∨ (R.1 = R'.1 ∧ R.2 ≤ R'.2 + 1) := by
    rcases eq_or_lt_of_le hkey with he | hk
    · have := key_inj hφ hφ' he; rw [this]; exact Or.inr ⟨rfl, by omega⟩
    · rcases key_lt hφ' hk with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, by omega⟩
  have hle1 : R.1 ≤ R'.1 := by rcases hlex with h | h <;> omega
  have hnd := seg_nodrop hR hR' hle1
  have hgeq := window_ge hr hC hy hlt.le hC' hy' hlt' hlex hnd h₀
    (fun k => if k = α then (traj F s R.1).h α else 0) (fun σ h1 h2 hCσ hyσ k hk => by
      rw [dotProduct_comm, h_colAt hr]
      dsimp only
      split_ifs with hkα
      · subst hkα
        have e1 := (htr α hα).1
        have e2 := ((hd.rw R hRs).transfer hr (τ := σ) h1 (hsv.mono (by omega)) α hα).1
        rw [← h_colAt hr, ← h_colAt hr, e2]
      · exact (hr.finv σ).pos k |>.le)
  rw [sum_eq_single α (fun b _ hb => by simp only [if_neg hb, zero_mul])
    (fun h => absurd (mem_univ α) h)] at hgeq
  simp only [if_true] at hgeq
  -- the heights of the moments
  have hx1 : xi F s ℓ R.1 R.2 ⬝ᵥ h₀ ≤ (traj F s R.1).h ℓ := by
    obtain ⟨x, hc, hF, -, -⟩ := callAt_data hr hC
    rw [dotProduct_comm, xi, ← hy, ← ht_eq hr.hU hF]
    obtain ⟨hnn, -, -⟩ := ws_facts hr hC
    have : 0 ≤ (ctxAt F s R.1).h ⬝ᵥ (ctxAt F s R.1).wsq F R.2 :=
      sum_nonneg fun l _ => mul_nonneg ((hr.finv R.1).pos l).le (hnn _ hlt.le l)
    unfold Ctx.ht; simp only [ctxAt] at this ⊢; linarith
  have hx2 : 0 < xi F s ℓ R'.1 (R'.2 + 1) ⬝ᵥ h₀ := by
    obtain ⟨x, hc, hF, -, -⟩ := callAt_data hr hC'
    rw [dotProduct_comm, xi, ← hy', ← ht_eq hr.hU hF]
    obtain ⟨-, hbig, hH⟩ := reset_basic hr hC' hlt'
    omega
  have hst : (traj F s R.1).h ℓ ≤ (traj F s (first F s B d t).1).h ℓ :=
    hr.hanti ((first_spec ⟨R, hRG⟩).2 R hRG) ℓ
  have hαpos : (0 : ℝ) < (traj F s R.1).h α := by exact_mod_cast (hr.finv R.1).pos α
  have hchain : ((traj F s R.1).h α : ℝ) * (Coef F s ℓ R R' α : ℝ) <
      (traj F s R.1).h α * M := by
    have h1 : (traj F s R.1).h α * Coef F s ℓ R R' α < (traj F s (first F s B d t).1).h ℓ := by
      unfold Coef; simp only [Nat.succ_eq_add_one] at hgeq; linarith
    have h1R : ((traj F s R.1).h α : ℝ) * (Coef F s ℓ R R' α : ℝ) <
        ((traj F s (first F s B d t).1).h ℓ : ℝ) := by exact_mod_cast h1
    linarith
  exact lt_of_mul_lt_mul_left hchain hαpos.le

end Prop1

end QuiverMutation.SimpleDesc.Phase
