import QuiverMutation.SmallCancel.FreeProd.Main
import QuiverMutation.SmallCancel.Certificate

/-!
# The window hypothesis for the explicit Collatz and KLR relators (free products, part 7)

`WinHyp` is derived from the pairwise window certificates `hCollatz_windows` / `hKLR_windows` of
`Certificate.lean` (the same injectivity argument as in `C6_of_windows2`). Consequently the factor `K` embeds in
`(C₂ * C₂ * C₂ * K) / ⟨⟨h_j · (g j)⁻¹⟩⟩` for the explicit Collatz and KLR words, for any `K` and any nontrivial `g j`.
-/

namespace SmallCancel.FP

open SmallCancel

/-- Window injectivity from the pairwise certificate. -/
theorem winInj_of_windows2 {W n L : ℕ} (h : Fin W → List (Fin 3))
    (hwin : ∀ k₁ k₂, k₁ ≤ k₂ → (winList2 h n L k₁ k₂).Nodup) :
    ∀ (k₁ k₂ : Fin W) (ε₁ ε₂ : Bool) (p₁ p₂ : ℕ), p₁ < n + 1 → p₂ < n + 1 →
      win (strW (h k₁) ε₁) L p₁ = win (strW (h k₂) ε₂) L p₂ → k₁ = k₂ ∧ ε₁ = ε₂ ∧ p₁ = p₂ := by
  intro k₁ k₂ ε₁ ε₂ p₁ p₂ h1 h2 he
  rcases le_total k₁ k₂ with hk | hk
  · have := List.inj_on_of_nodup_map (hwin k₁ k₂ hk) (mem_triples2 k₁ k₂ (Or.inl rfl) ε₁ h1)
      (mem_triples2 k₁ k₂ (Or.inr rfl) ε₂ h2) he
    simpa only [Prod.mk.injEq] using this
  · have := List.inj_on_of_nodup_map (hwin k₂ k₁ hk) (mem_triples2 k₂ k₁ (Or.inr rfl) ε₁ h1)
      (mem_triples2 k₂ k₁ (Or.inl rfl) ε₂ h2) he
    simpa only [Prod.mk.injEq] using this

theorem winHyp_collatz : WinHyp hCollatz 66 10 :=
  ⟨hCollatz_length, by norm_num, by norm_num, winInj_of_windows2 hCollatz hCollatz_windows, by norm_num⟩

theorem winHyp_klr : WinHyp hKLR 54 8 :=
  ⟨hKLR_length, by norm_num, by norm_num, winInj_of_windows2 hKLR hKLR_windows, by norm_num⟩

/-- **SC-Embed for the Collatz identifying relators.** -/
theorem embed_collatz {K : Type} [Group K] {g : Fin 6 → K} (hg1 : ∀ j, g j ≠ 1) {k : K}
    (hk : ofK k ∈ Subgroup.normalClosure (Set.range fun j => prodW (relW (hCollatz j) (g j)))) :
    k = 1 :=
  embed_K_relW winHyp_collatz hCollatz_reduced hg1 hk

/-- **SC-Embed for the KLR identifying relators.** -/
theorem embed_klr {K : Type} [Group K] {g : Fin 4 → K} (hg1 : ∀ j, g j ≠ 1) {k : K}
    (hk : ofK k ∈ Subgroup.normalClosure (Set.range fun j => prodW (relW (hKLR j) (g j)))) :
    k = 1 :=
  embed_K_relW winHyp_klr hKLR_reduced hg1 hk

end SmallCancel.FP
