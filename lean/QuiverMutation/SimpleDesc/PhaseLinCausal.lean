import QuiverMutation.SimpleDesc.PhaseLinGroups
import QuiverMutation.LinN.CausalN

/-!
# LPB: the causal chain in outer-write time (`LPB-PROOF.md` Lemma 5.6, second case)

The ghost columns `x_k(τ)` of the run satisfy the hypotheses `LinN.CausalHypN` (time = outer writes, `Pos` = positive
pairing, `Comp` = pair division): a call on `y` changes only `y`, whose partner is a label of `S` pairing positively
with it; a close-pair move changes `y` (partner `x`, shorter) and, for a pair division, `x` (partner `y`, at most
twice as tall); a pair division divides the product of heights by at least `4`. Hence (`anchor_causal`): if at a
call on `ℓ` at time `t` a label `a` has `2h_a ≤ h_ℓ` and its column changes at a write `σ ≥ t`, then
`log₂(h_ℓ(t)/h_a(t)) ≤ 1 + 2(A(t) − A(σ+1))`, `A(τ) = Σ_k log₂ h_k(τ)`.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset

variable {n : ℕ}

section Causal

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : Fuel} {s : OSt n}

/-- Write `τ` is a pair division. -/
def CompAt (F : Fuel) (s : OSt n) (τ : ℕ) : Prop :=
  ∃ x y, choosePair (traj F s τ).E (traj F s τ).h = some (x, y) ∧ (traj F s τ).h x ≠ (traj F s τ).h y ∧
    (∀ j, (⟨(traj F s τ).E, (traj F s τ).h, y⟩ : Ctx n).inS j → symA (traj F s τ).E y j ≤ 0) ∧
    symA (traj F s τ).E x y = 2 ∧
    stepPh F (traj F s τ).E (traj F s τ).h =
      .next (pdivMat x y ((traj F s τ).h x / ((traj F s τ).h y - (traj F s τ).h x)))

/-- The log-height potential `A(τ) = Σ_k log₂ h_k(τ)`. -/
noncomputable def Apot (F : Fuel) (s : OSt n) (τ : ℕ) : ℝ := ∑ k, Real.logb 2 ((traj F s τ).h k : ℝ)

variable (hr : RunOK U h₀ P F s)
include hr

/-- **The causal hypotheses** on every window of outer writes. -/
theorem causal_hyp (t₀ t₁ : ℕ) :
    LinN.CausalHypN (fun τ k => col (traj F s τ).Mt k) (fun u => ((h₀ ⬝ᵥ u : ℤ) : ℝ))
      (fun u w => 0 < bil (U + Uᵀ) u w) (CompAt F s) t₀ t₁ := by
  have hhR : ∀ τ k, ((h₀ ⬝ᵥ col (traj F s τ).Mt k : ℤ) : ℝ) = ((traj F s τ).h k : ℝ) := fun τ k => by
    rw [h_colAt hr]
  refine ⟨fun τ _ _ k => ?_, fun τ _ _ k => ?_, fun τ _ _ i hch => ?_, fun τ _ _ hC => ?_⟩
  · simp only [hhR]; exact_mod_cast (hr.finv τ).pos k
  · simp only [hhR]; exact_mod_cast hr.hmono τ k
  · simp only at hch ⊢
    simp only [hhR]
    by_cases hN : IsNext F (traj F s τ)
    swap
    · exact absurd (by show col (ostep F (traj F s τ)).Mt i = _; rw [ostep_of_not hN]) hch
    obtain ⟨M, hM⟩ := hN
    have hMt : (traj F s (τ + 1)).Mt = (traj F s τ).Mt * M := by
      show (ostep F (traj F s τ)).Mt = _; unfold ostep; rw [hM]
    obtain ⟨x, y, hc, hne, hcase⟩ := step_cases hM
    have hxy := choosePair_ne hc
    have hlt : (traj F s τ).h x < (traj F s τ).h y := by
      rcases (choosePair_spec hc).2.1 with h1 | h1
      · exact h1
      · exact absurd h1.1 hne
    have hxyp := (choosePair_spec hc).1
    have hpos := (hr.finv τ).pos
    have hsym : ∀ a c, symA (traj F s τ).E a c = symA (traj F s τ).E c a := fun a c => by
      simp [symA, add_comm]
    have hG := G_colAt hr τ
    rcases hcase with ⟨⟨j, hj, hp⟩, W, ε, -, rfl⟩ | ⟨hclose, -, rfl⟩ | ⟨hclose, h2, rfl⟩
    · have hiy : i = y := by
        by_contra h; apply hch; rw [hMt, col_colOp_mul, if_neg h]
      subst hiy
      have hj' : 2 * (traj F s τ).h j ≤ (traj F s τ).h i := hj
      have hjp : 0 < symA (traj F s τ).E i j := by simpa [Ctx.p, Ctx.G] using hp
      refine ⟨j, fun e => ?_, by rw [← hG]; exact hjp, Or.inl ?_⟩
      · subst e; have := hpos j; omega
      · exact_mod_cast (show (traj F s τ).h j ≤ (traj F s τ).h i by have := hpos j; omega)
    · have hiy : i = y := by
        by_contra h; apply hch; rw [hMt, col_colOp_mul, if_neg h]
      subst hiy
      refine ⟨x, hxy, by rw [← hG, hsym]; exact hxyp, Or.inl ?_⟩
      exact_mod_cast hlt.le
    · have hxS : ¬ 2 * (traj F s τ).h x ≤ (traj F s τ).h y := fun h2' => by
        have h3 := hclose x h2'; have h4 := hsym y x; linarith
      by_cases hix : i = x
      · subst hix
        refine ⟨y, hxy.symm, by rw [← hG]; exact hxyp, Or.inr ⟨⟨i, y, hc, hne, hclose, h2, hM⟩, ?_⟩⟩
        exact_mod_cast (show (traj F s τ).h y ≤ 2 * (traj F s τ).h i by omega)
      · have hiy : i = y := by
          by_contra h; apply hch; rw [hMt, col_pdiv_mul _ hxy, if_neg hix, if_neg h]
        subst hiy
        refine ⟨x, hxy, by rw [← hG, hsym]; exact hxyp, Or.inl ?_⟩
        exact_mod_cast hlt.le
  · obtain ⟨x, y, hc, hne, hclose, h2, hM⟩ := hC
    simp only [hhR]
    have hMt : (traj F s (τ + 1)).Mt = (traj F s τ).Mt * pdivMat x y
        ((traj F s τ).h x / ((traj F s τ).h y - (traj F s τ).h x)) := by
      show (ostep F (traj F s τ)).Mt = _; unfold ostep; rw [hM]
    have hxy := choosePair_ne hc
    have hlt : (traj F s τ).h x < (traj F s τ).h y := by
      rcases (choosePair_spec hc).2.1 with h1 | h1
      · exact h1
      · exact absurd h1.1 hne
    have hxyp := (choosePair_spec hc).1
    have hsym : ∀ a c, symA (traj F s τ).E a c = symA (traj F s τ).E c a := fun a c => by
      simp [symA, add_comm]
    have hxS : ¬ 2 * (traj F s τ).h x ≤ (traj F s τ).h y := fun h2' => by
      have h3 := hclose x h2'; have h4 := hsym y x; linarith
    have hpos := (hr.finv τ).pos
    have hpos1 := (hr.finv (τ + 1)).pos
    set j := (traj F s τ).h x / ((traj F s τ).h y - (traj F s τ).h x) with hj
    have hh := h_colAt hr τ
    have hh1 := h_colAt hr (τ + 1)
    have hoff : ∀ k, k ≠ x → k ≠ y → (traj F s (τ + 1)).h k = (traj F s τ).h k := fun k hkx hky => by
      rw [← hh1, ← hh, hMt, col_pdiv_mul _ hxy, if_neg hkx, if_neg hky]
    have hvx : (traj F s (τ + 1)).h x = (1 + j) * (traj F s τ).h x + (-j) * (traj F s τ).h y := by
      rw [← hh1, hMt, col_pdiv_mul _ hxy, if_pos rfl, sub_eq_add_neg, ← neg_smul, dot_lin, hh, hh]
    have hvy : (traj F s (τ + 1)).h y = (-(j + 2)) * (traj F s τ).h x + (j + 1) * (traj F s τ).h y := by
      rw [← hh1, hMt, col_pdiv_mul _ hxy, if_neg (Ne.symm hxy), if_pos rfl, dot_lin, hh, hh]
    have hpx := hpos1 x
    have hpy := hpos1 y
    have hsum : (traj F s (τ + 1)).h x + (traj F s (τ + 1)).h y = (traj F s τ).h y - (traj F s τ).h x := by
      rw [hvx, hvy]; ring
    have h4 : 4 * ((traj F s (τ + 1)).h x * (traj F s (τ + 1)).h y) ≤
        (traj F s τ).h x * (traj F s τ).h y := by
      have hsq : 4 * ((traj F s (τ + 1)).h x * (traj F s (τ + 1)).h y) ≤
          ((traj F s τ).h y - (traj F s τ).h x) ^ 2 := by
        rw [← hsum]; nlinarith [sq_nonneg ((traj F s (τ + 1)).h x - (traj F s (τ + 1)).h y)]
      have := hpos x
      nlinarith
    set Q : ℝ := ∏ k ∈ (univ.erase x).erase y, ((traj F s τ).h k : ℝ)
    have hQ : ∏ k ∈ (univ.erase x).erase y, ((traj F s (τ + 1)).h k : ℝ) = Q :=
      prod_congr rfl fun k hk => by
        simp only [mem_erase] at hk; rw [hoff k hk.2.1 hk.1]
    have hQ0 : 0 ≤ Q := prod_nonneg fun k _ => by exact_mod_cast (hpos k).le
    have hyx : y ∈ univ.erase x := mem_erase.2 ⟨Ne.symm hxy, mem_univ _⟩
    rw [← mul_prod_erase univ _ (mem_univ x), ← mul_prod_erase _ _ hyx, hQ,
      ← mul_prod_erase univ _ (mem_univ x), ← mul_prod_erase _ _ hyx]
    have h4R : 4 * (((traj F s (τ + 1)).h x : ℝ) * (traj F s (τ + 1)).h y) ≤
        ((traj F s τ).h x : ℝ) * (traj F s τ).h y := by exact_mod_cast h4
    nlinarith

/-- **The anchor ratio, changed column** (`LPB-PROOF.md` Lemma 5.6 via `LinN.causal_chain_N`). -/
theorem anchor_causal {t σ : ℕ} {a : Fin n} (hC : CallAt F s t)
    (hta : 2 * (traj F s t).h a ≤ (traj F s t).h (ctxAt F s t).y) (htσ : t ≤ σ)
    (hch : col (traj F s (σ + 1)).Mt a ≠ col (traj F s σ).Mt a) :
    Real.logb 2 (((traj F s t).h (ctxAt F s t).y : ℝ) / (traj F s t).h a) ≤
      1 + 2 * (Apot F s t - Apot F s (σ + 1)) := by
  classical
  obtain ⟨-, x, hc, -, -⟩ := hC
  set ℓ := (ctxAt F s t).y
  have hpos := (hr.finv t).pos
  set S := (univ : Finset (Fin n)).filter (fun k => (traj F s t).h k < (traj F s t).h ℓ)
  have hc' : choosePair (traj F s t).E (traj F s t).h = some (x, ℓ) := hc
  have hmain := LinN.causal_chain_N (causal_hyp hr t (σ + 1)) S
    (fun b hb c hc2 hbc => by
      simp only [S, mem_filter, mem_univ, true_and] at hb hc2
      simp only [not_lt]
      rw [← G_colAt hr t]
      exact lower_obtuse hc' hbc hb hc2)
    ((traj F s t).h ℓ : ℝ) (by exact_mod_cast hpos ℓ)
    (fun k hk => by
      simp only [S, mem_filter, mem_univ, true_and, not_lt] at hk
      simp only [h_colAt hr]
      have : ((traj F s t).h ℓ : ℝ) ≤ (traj F s t).h k := by exact_mod_cast hk
      have h0 : (0 : ℝ) < (traj F s t).h ℓ := by exact_mod_cast hpos ℓ
      linarith)
    a (by simp only [S, mem_filter, mem_univ, true_and]; have := hpos a; omega)
    ⟨σ, htσ, by omega, hch⟩ 1 one_pos
  simp only [h_colAt hr] at hmain
  have hA : ∀ τ, Lin28.heightPot (fun τ k => col (traj F s τ).Mt k) (fun u => ((h₀ ⬝ᵥ u : ℤ) : ℝ)) 1 τ =
      Apot F s τ := fun τ => by
    unfold Lin28.heightPot Apot
    exact sum_congr rfl fun k _ => by simp only [h_colAt hr, div_one]
  rw [hA, hA] at hmain
  exact hmain

end Causal

end QuiverMutation.SimpleDesc.Phase
