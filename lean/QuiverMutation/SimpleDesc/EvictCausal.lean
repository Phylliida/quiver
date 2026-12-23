import QuiverMutation.SimpleDesc.EvictGroups
import QuiverMutation.SimpleDesc.PhaseLinCausal
import QuiverMutation.LinN.CausalN

/-!
# LEVICT (copy of `PhaseLinCausal.lean` for `stepEv`): the causal chain in outer-write time (`LPB-PROOF.md` Lemma 5.6, second case)

The ghost columns `x_k(τ)` of the run satisfy the hypotheses `LinN.CausalHypN` (time = outer writes, `Pos` = positive
pairing, `Comp` = pair division): a call on `y` changes only `y`, whose partner is a label of `S` pairing positively
with it; a close-pair move changes `y` (partner `x`, shorter) and, for a pair division, `x` (partner `y`, at most
twice as tall); a pair division divides the product of heights by at least `4`. Hence (`eanchor_causal`): if at a
call on `ℓ` at time `t` a label `a` has `2h_a ≤ h_ℓ` and its column changes at a write `σ ≥ t`, then
`log₂(h_ℓ(t)/h_a(t)) ≤ 1 + 2(A(t) − A(σ+1))`, `A(τ) = Σ_k log₂ h_k(τ)`.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase

variable {n : ℕ}

section Causal

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n}

/-- Write `τ` is a pair division. -/
def ECompAt (F : EvFuel) (s : OSt n) (τ : ℕ) : Prop :=
  ∃ x y, choosePair (etraj F s τ).E (etraj F s τ).h = some (x, y) ∧ (etraj F s τ).h x ≠ (etraj F s τ).h y ∧
    (∀ j, (⟨(etraj F s τ).E, (etraj F s τ).h, y⟩ : Ctx n).inS j → symA (etraj F s τ).E y j ≤ 0) ∧
    symA (etraj F s τ).E x y = 2 ∧
    stepEv F (etraj F s τ).E (etraj F s τ).h =
      .next (pdivMat x y ((etraj F s τ).h x / ((etraj F s τ).h y - (etraj F s τ).h x)))

/-- The log-height potential `A(τ) = Σ_k log₂ h_k(τ)`. -/
noncomputable def EApot (F : EvFuel) (s : OSt n) (τ : ℕ) : ℝ := ∑ k, Real.logb 2 ((etraj F s τ).h k : ℝ)

variable (hr : ERunOK U h₀ P F s)
include hr

/-- **The causal hypotheses** on every window of outer writes. -/
theorem ecausal_hyp (t₀ t₁ : ℕ) :
    LinN.CausalHypN (fun τ k => col (etraj F s τ).Mt k) (fun u => ((h₀ ⬝ᵥ u : ℤ) : ℝ))
      (fun u w => 0 < bil (U + Uᵀ) u w) (ECompAt F s) t₀ t₁ := by
  have hhR : ∀ τ k, ((h₀ ⬝ᵥ col (etraj F s τ).Mt k : ℤ) : ℝ) = ((etraj F s τ).h k : ℝ) := fun τ k => by
    rw [eh_colAt hr]
  refine ⟨fun τ _ _ k => ?_, fun τ _ _ k => ?_, fun τ _ _ i hch => ?_, fun τ _ _ hC => ?_⟩
  · simp only [hhR]; exact_mod_cast (hr.finv τ).pos k
  · simp only [hhR]; exact_mod_cast hr.hmono τ k
  · simp only at hch ⊢
    simp only [hhR]
    by_cases hN : EIsNext F (etraj F s τ)
    swap
    · exact absurd (by show col (eostep F (etraj F s τ)).Mt i = _; rw [eostep_of_not hN]) hch
    obtain ⟨M, hM⟩ := hN
    have hMt : (etraj F s (τ + 1)).Mt = (etraj F s τ).Mt * M := by
      show (eostep F (etraj F s τ)).Mt = _; unfold eostep; rw [hM]
    obtain ⟨x, y, hc, hne, hcase⟩ := estep_cases hM
    have hxy := choosePair_ne hc
    have hlt : (etraj F s τ).h x < (etraj F s τ).h y := by
      rcases (choosePair_spec hc).2.1 with h1 | h1
      · exact h1
      · exact absurd h1.1 hne
    have hxyp := (choosePair_spec hc).1
    have hpos := (hr.finv τ).pos
    have hsym : ∀ a c, symA (etraj F s τ).E a c = symA (etraj F s τ).E c a := fun a c => by
      simp [symA, add_comm]
    have hG := eG_colAt hr τ
    rcases hcase with ⟨⟨j, hj, hp⟩, W, ε, -, rfl⟩ | ⟨hclose, -, rfl⟩ | ⟨hclose, h2, rfl⟩
    · have hiy : i = y := by
        by_contra h; apply hch; rw [hMt, col_colOp_mul, if_neg h]
      subst hiy
      have hj' : 2 * (etraj F s τ).h j ≤ (etraj F s τ).h i := hj
      have hjp : 0 < symA (etraj F s τ).E i j := by simpa [Ctx.p, Ctx.G] using hp
      refine ⟨j, fun e => ?_, by rw [← hG]; exact hjp, Or.inl ?_⟩
      · subst e; have := hpos j; omega
      · exact_mod_cast (show (etraj F s τ).h j ≤ (etraj F s τ).h i by have := hpos j; omega)
    · have hiy : i = y := by
        by_contra h; apply hch; rw [hMt, col_colOp_mul, if_neg h]
      subst hiy
      refine ⟨x, hxy, by rw [← hG, hsym]; exact hxyp, Or.inl ?_⟩
      exact_mod_cast hlt.le
    · have hxS : ¬ 2 * (etraj F s τ).h x ≤ (etraj F s τ).h y := fun h2' => by
        have h3 := hclose x h2'; have h4 := hsym y x; linarith
      by_cases hix : i = x
      · subst hix
        refine ⟨y, hxy.symm, by rw [← hG]; exact hxyp, Or.inr ⟨⟨i, y, hc, hne, hclose, h2, hM⟩, ?_⟩⟩
        exact_mod_cast (show (etraj F s τ).h y ≤ 2 * (etraj F s τ).h i by omega)
      · have hiy : i = y := by
          by_contra h; apply hch; rw [hMt, col_pdiv_mul _ hxy, if_neg hix, if_neg h]
        subst hiy
        refine ⟨x, hxy, by rw [← hG, hsym]; exact hxyp, Or.inl ?_⟩
        exact_mod_cast hlt.le
  · obtain ⟨x, y, hc, hne, hclose, h2, hM⟩ := hC
    simp only [hhR]
    have hMt : (etraj F s (τ + 1)).Mt = (etraj F s τ).Mt * pdivMat x y
        ((etraj F s τ).h x / ((etraj F s τ).h y - (etraj F s τ).h x)) := by
      show (eostep F (etraj F s τ)).Mt = _; unfold eostep; rw [hM]
    have hxy := choosePair_ne hc
    have hlt : (etraj F s τ).h x < (etraj F s τ).h y := by
      rcases (choosePair_spec hc).2.1 with h1 | h1
      · exact h1
      · exact absurd h1.1 hne
    have hxyp := (choosePair_spec hc).1
    have hsym : ∀ a c, symA (etraj F s τ).E a c = symA (etraj F s τ).E c a := fun a c => by
      simp [symA, add_comm]
    have hxS : ¬ 2 * (etraj F s τ).h x ≤ (etraj F s τ).h y := fun h2' => by
      have h3 := hclose x h2'; have h4 := hsym y x; linarith
    have hpos := (hr.finv τ).pos
    have hpos1 := (hr.finv (τ + 1)).pos
    set j := (etraj F s τ).h x / ((etraj F s τ).h y - (etraj F s τ).h x) with hj
    have hh := eh_colAt hr τ
    have hh1 := eh_colAt hr (τ + 1)
    have hoff : ∀ k, k ≠ x → k ≠ y → (etraj F s (τ + 1)).h k = (etraj F s τ).h k := fun k hkx hky => by
      rw [← hh1, ← hh, hMt, col_pdiv_mul _ hxy, if_neg hkx, if_neg hky]
    have hvx : (etraj F s (τ + 1)).h x = (1 + j) * (etraj F s τ).h x + (-j) * (etraj F s τ).h y := by
      rw [← hh1, hMt, col_pdiv_mul _ hxy, if_pos rfl, sub_eq_add_neg, ← neg_smul, dot_lin, hh, hh]
    have hvy : (etraj F s (τ + 1)).h y = (-(j + 2)) * (etraj F s τ).h x + (j + 1) * (etraj F s τ).h y := by
      rw [← hh1, hMt, col_pdiv_mul _ hxy, if_neg (Ne.symm hxy), if_pos rfl, dot_lin, hh, hh]
    have hpx := hpos1 x
    have hpy := hpos1 y
    have hsum : (etraj F s (τ + 1)).h x + (etraj F s (τ + 1)).h y = (etraj F s τ).h y - (etraj F s τ).h x := by
      rw [hvx, hvy]; ring
    have h4 : 4 * ((etraj F s (τ + 1)).h x * (etraj F s (τ + 1)).h y) ≤
        (etraj F s τ).h x * (etraj F s τ).h y := by
      have hsq : 4 * ((etraj F s (τ + 1)).h x * (etraj F s (τ + 1)).h y) ≤
          ((etraj F s τ).h y - (etraj F s τ).h x) ^ 2 := by
        rw [← hsum]; nlinarith [sq_nonneg ((etraj F s (τ + 1)).h x - (etraj F s (τ + 1)).h y)]
      have := hpos x
      nlinarith
    set Q : ℝ := ∏ k ∈ (univ.erase x).erase y, ((etraj F s τ).h k : ℝ)
    have hQ : ∏ k ∈ (univ.erase x).erase y, ((etraj F s (τ + 1)).h k : ℝ) = Q :=
      prod_congr rfl fun k hk => by
        simp only [mem_erase] at hk; rw [hoff k hk.2.1 hk.1]
    have hQ0 : 0 ≤ Q := prod_nonneg fun k _ => by exact_mod_cast (hpos k).le
    have hyx : y ∈ univ.erase x := mem_erase.2 ⟨Ne.symm hxy, mem_univ _⟩
    rw [← mul_prod_erase univ _ (mem_univ x), ← mul_prod_erase _ _ hyx, hQ,
      ← mul_prod_erase univ _ (mem_univ x), ← mul_prod_erase _ _ hyx]
    have h4R : 4 * (((etraj F s (τ + 1)).h x : ℝ) * (etraj F s (τ + 1)).h y) ≤
        ((etraj F s τ).h x : ℝ) * (etraj F s τ).h y := by exact_mod_cast h4
    nlinarith

/-- **The eanchor ratio, changed column** (`LPB-PROOF.md` Lemma 5.6 via `LinN.causal_chain_N`). -/
theorem eanchor_causal {t σ : ℕ} {a : Fin n} (hC : ECallAt F s t)
    (hta : 2 * (etraj F s t).h a ≤ (etraj F s t).h (ectxAt F s t).y) (htσ : t ≤ σ)
    (hch : col (etraj F s (σ + 1)).Mt a ≠ col (etraj F s σ).Mt a) :
    Real.logb 2 (((etraj F s t).h (ectxAt F s t).y : ℝ) / (etraj F s t).h a) ≤
      1 + 2 * (EApot F s t - EApot F s (σ + 1)) := by
  classical
  obtain ⟨-, x, hc, -, -⟩ := hC
  set ℓ := (ectxAt F s t).y
  have hpos := (hr.finv t).pos
  set S := (univ : Finset (Fin n)).filter (fun k => (etraj F s t).h k < (etraj F s t).h ℓ)
  have hc' : choosePair (etraj F s t).E (etraj F s t).h = some (x, ℓ) := hc
  have hmain := LinN.causal_chain_N (ecausal_hyp hr t (σ + 1)) S
    (fun b hb c hc2 hbc => by
      simp only [S, mem_filter, mem_univ, true_and] at hb hc2
      simp only [not_lt]
      rw [← eG_colAt hr t]
      exact lower_obtuse hc' hbc hb hc2)
    ((etraj F s t).h ℓ : ℝ) (by exact_mod_cast hpos ℓ)
    (fun k hk => by
      simp only [S, mem_filter, mem_univ, true_and, not_lt] at hk
      simp only [eh_colAt hr]
      have : ((etraj F s t).h ℓ : ℝ) ≤ (etraj F s t).h k := by exact_mod_cast hk
      have h0 : (0 : ℝ) < (etraj F s t).h ℓ := by exact_mod_cast hpos ℓ
      linarith)
    a (by simp only [S, mem_filter, mem_univ, true_and]; have := hpos a; omega)
    ⟨σ, htσ, by omega, hch⟩ 1 one_pos
  simp only [eh_colAt hr] at hmain
  have hA : ∀ τ, Lin28.heightPot (fun τ k => col (etraj F s τ).Mt k) (fun u => ((h₀ ⬝ᵥ u : ℤ) : ℝ)) 1 τ =
      EApot F s τ := fun τ => by
    unfold Lin28.heightPot EApot
    exact sum_congr rfl fun k _ => by simp only [eh_colAt hr, div_one]
  rw [hA, hA] at hmain
  exact hmain

end Causal

end QuiverMutation.SimpleDesc.Evict
